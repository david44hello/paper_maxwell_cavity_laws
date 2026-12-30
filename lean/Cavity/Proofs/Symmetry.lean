-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.FinitePipe

@[expose] public section

/-! Symmetrization for a standing wave. The integration coordinate
here is the original axial frequency, before translating by k₀. -/
open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.FinitePipe
noncomputable section

theorem pointwise (p : ℂ) (hp : ‖p‖ = 1) (g : ℝ → ℝ) (x : ℝ) :
    ‖symmetricWindow p g x‖^2 =
    (g x^2 + g (-x)^2 + 2*(p^2).re*g x*g (-x))/4 := by
  have h : p.re*p.re + p.im*p.im = 1 := by
    change Complex.normSq p = 1
    rw [Complex.normSq_eq_norm_sq, hp, one_pow]
  rw [symmetricWindow, norm_div, div_pow, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  linear_combination (g x*g x + g (-x)*g (-x)) * h

theorem real_pairing {F : ℝ → ℂ} {p : ℂ} {g : ℝ → ℝ} {z : ℝ}
    (symm : ∀ x, F (-x) = conj (F x))
    (hi : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    (∫ x, F x * symmetricWindow p g x) = (z : ℂ) := by
  have hk := hi.const_mul p
  have hk' := hk.comp_neg
  have hz : (∫ x, p * (F (-x) * (g (-x) : ℂ))) = z := by
    rw [integral_neg_eq_self (fun x => p * (F x * (g x : ℂ))) volume,
      integral_const_mul, phase]
  have identity (x : ℝ) :
      F x * symmetricWindow p g x = (p * (F x * (g x : ℂ)) +
      conj (p * (F (-x) * (g (-x) : ℂ)))) / 2 := by
    rw [symmetricWindow,symm]
    simp only [map_mul,starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  simp_rw [identity]
  have hc : Integrable (fun x => conj (p * (F (-x) * (g (-x) : ℂ)))) := by
    apply hk'.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk'.1)
    filter_upwards with x
    simp
  rw [integral_div, integral_add hk hc, integral_conj, hz, integral_const_mul, phase,
    Complex.conj_ofReal]
  ring

theorem cross_integrable {W g : ℝ → ℝ} (hw : ∀ x, 0 < W x)
    (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => g x * g (-x) / W x) := by
  have hm : Continuous (fun x => g x * g (-x) / W x) :=
    (hg.mul (hg.comp continuous_neg)).div hc fun x => (hw x).ne'
  apply (hi.add hi.comp_neg).mono' hm.aestronglyMeasurable
  filter_upwards with x
  change ‖g x * g (-x) / W x‖ ≤ g x ^ 2 / W x + g (-x) ^ 2 / W (-x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hw x),abs_mul, he, ← add_div]
  apply div_le_div_of_nonneg_right _ (hw x).le
  nlinarith [sq_abs (g x),sq_abs (g (-x)),sq_nonneg (|g x|-|g (-x)|),
    mul_nonneg (abs_nonneg (g x)) (abs_nonneg (g (-x)))]

theorem symmetric_cost {W g : ℝ → ℝ} {p : ℂ} (hp : ‖p‖ = 1)
    (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => ‖symmetricWindow p g x‖ ^ 2 / W x) ∧
    (∫ x, ‖symmetricWindow p g x‖ ^ 2 / W x) ≤
      ((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2 := by
  have hx := cross_integrable hw hc hg he hi
  have hi' : Integrable (fun x => g (-x) ^ 2 / W (-x)) := hi.comp_neg
  have hsum : Integrable (fun x => g x^2 / W x + g (-x)^2 / W (-x)) := hi.add hi'
  have hmul := hx.const_mul (2 * (p^2).re)
  have hf : (fun x => ‖symmetricWindow p g x‖ ^ 2 / W x) =
      (fun x => (g x^2 / W x + g (-x)^2 / W (-x) +
        2 * (p^2).re * (g x*g (-x)/W x)) / 4) := by
    funext x
    rw [pointwise p hp,he]
    ring
  rw [hf]
  refine ⟨(hsum.add hmul).div_const _,?_⟩
  rw [integral_div,integral_add hsum hmul,integral_add hi hi',integral_const_mul,
    integral_neg_eq_self (fun x => g x^2 / W x) volume]
  have h : |(p^2).re| ≤ 1 := (Complex.abs_re_le_norm (p^2)).trans_eq (by rw [norm_pow,hp,one_pow])
  have hh (c : ℝ) : (p^2).re * c ≤ |c| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  linarith [hh (∫ x, g x*g (-x)/W x)]

theorem weighted_complex {W : ℝ → ℝ} (F g : ℝ → ℂ)
    (hp : ∀ y, 0 < W y)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (hg : Integrable (fun y => ‖g y‖ ^ 2 / W y))
    {A : ℝ} (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A) :
    ‖∫ y, F y * g y‖ ^ 2 ≤ A * (∫ y, ‖g y‖ ^ 2 / W y) := by
  have bound := weighted (fun y => (‖F y‖ : ℂ)) (fun y => ‖g y‖) hp
    (by simpa only [Complex.norm_real, Real.norm_eq_abs,abs_norm] using hf)
    hg ha (by simpa only [Complex.norm_real, Real.norm_eq_abs,abs_norm] using hb)
  have h := norm_integral_le_integral_norm (μ := volume) (fun y => F y * g y)
  simp only [norm_mul] at h
  have he : (∫ y, (‖F y‖ : ℂ) * (‖g y‖ : ℂ)) =
      ((∫ y, ‖F y‖ * ‖g y‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at bound
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans bound

theorem standing_tightening {F : ℝ → ℂ} {p : ℂ} {g W : ℝ → ℝ} {z A : ℝ}
    (hp : ‖p‖ = 1) (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g)
    (he : ∀ x, W (-x) = W x) (hi : Integrable (fun x => g x ^ 2 / W x))
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A)
    (symm : ∀ x, F (-x) = conj (F x))
    (hfg : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    z ^ 2 ≤ A * (((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2) := by
  obtain ⟨h1,h2⟩ := symmetric_cost hp hw hc hg he hi
  have h := weighted_complex F (symmetricWindow p g) hw hf h1 ha hb
  rw [real_pairing symm hfg phase, Complex.norm_real, Real.norm_eq_abs,sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left h2 ha.le)

end
end Cavity.FinitePipe
