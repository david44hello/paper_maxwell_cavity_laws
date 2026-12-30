-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

noncomputable section
namespace Cavity.Dipole

open Filter intervalIntegral
open scoped Real Topology ComplexConjugate

private theorem sq_parts (z : ℂ) :
    ‖z‖ ^ 2 = z.re * z.re + z.im * z.im :=
  (Complex.normSq_eq_norm_sq z).symm

theorem angular_cancel (k r : ℝ) (w E : ℂ) :
    angular k r w E =
      2 * π * (‖w‖ ^ 2 + k ^ 4 * r ^ 4 / 16 * ‖E‖ ^ 2) +
        π * k ^ 2 * r ^ 2 * ‖E‖ ^ 2 := by
  simp only [angular, sq_parts, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem bore_integral (ε L k a : ℝ) (w E : ℂ) :
    bore ε L k a w E = boreScale ε L a *
      (‖w‖ ^ 2 + ((k * a) ^ 2 / 4 + (k * a) ^ 4 / 48) * ‖E‖ ^ 2) := by
  have h : (fun r : ℝ => angular k r w E * r) =
      (fun r : ℝ => (2 * π * ‖w‖ ^ 2) * r ^ 1 +
        (π * k ^ 2 * ‖E‖ ^ 2) * r ^ 3 +
        (π * k ^ 4 / 8 * ‖E‖ ^ 2) * r ^ 5) := by
    funext r
    rw [angular_cancel]
    ring
  unfold bore boreScale
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

variable {u v E s V : ℂ}

theorem bore_energies (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v) :
    bore ε L k a u E = boreScale ε L a *
      (poly (k * a) 12 / 48 * ‖E‖ ^ 2 + phase E s / 2 + ‖s‖ ^ 2 / 4) ∧
    bore ε L k a v E = boreScale ε L a *
      (poly (k * a) 12 / 48 * ‖E‖ ^ 2 - phase E s / 2 + ‖s‖ ^ 2 / 4) := by
  rw [bore_integral, bore_integral, hE, hs]
  constructor <;>
    simp only [poly, phase, sq_parts, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] <;>
    ring

theorem bore_difference (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v) :
    bore ε L k a u E - bore ε L k a v E = boreScale ε L a * phase E s := by
  obtain ⟨he, hm⟩ := bore_energies ε L k a hE hs
  rw [he, hm]
  ring

theorem imbalance (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    (bore ε L k a v E < bore ε L k a u E ↔ 0 < phase E s) ∧
    (bore ε L k a u E < bore ε L k a v E ↔ phase E s < 0) ∧
    (bore ε L k a u E = bore ε L k a v E ↔ phase E s = 0) := by
  have hd := bore_difference ε L k a hE hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, hd, mul_pos_iff_of_pos_left hp]
  · rw [← sub_neg, hd]
    simpa using (mul_lt_mul_iff_right₀ hp :
      boreScale ε L a * phase E s < boreScale ε L a * 0 ↔ phase E s < 0)
  · rw [← sub_eq_zero, hd, mul_eq_zero, or_iff_right hp.ne']

theorem bore_max (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * cusp (k * a) E s := by
  obtain ⟨he, hm⟩ := bore_energies ε L k a hE hs
  rw [he, hm]
  unfold cusp
  rcases le_total 0 (phase E s) with ht | ht
  · rw [abs_of_nonneg ht]
    apply max_eq_left
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    linarith
  · rw [abs_of_nonpos ht, max_eq_right]
    · ring
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      linarith

theorem unique_minimum (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ≤
      max (bore ε L k a u E) (bore ε L k a v E) ∧
    (max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ↔ s = 0) := by
  rw [bore_max ε L k a hE hs hp]
  by_cases h : s = 0
  · simp [h, cusp, phase]
  have hlt : boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) <
      boreScale ε L a * cusp (k * a) E s := by
    refine mul_lt_mul_of_pos_left ?_ hp
    unfold cusp
    linarith [abs_nonneg (phase E s), pow_pos (norm_pos_iff.mpr h) 2]
  exact ⟨hlt.le, iff_of_false (ne_of_gt hlt) h⟩

variable {ε L k a η ω σ U : ℝ}

theorem voltage_sq (h : Inputs ε L k a η ω σ U u v E s V) :
    ‖V‖ ^ 2 = L ^ 2 * ‖E‖ ^ 2 := by
  rw [h.voltage]
  simp only [sq_parts, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cusp_bound (h : Inputs ε L k a η ω σ U u v E s V) :
    1 / σ * (π * (k * a) ^ 2 / (η * (k * L))) *
      bracket (k * a) L E s V ≤ ω * U := by
  have hp : 0 < boreScale ε L a := by
    have := h.hε
    have := h.hL
    have := h.ha
    unfold boreScale
    positivity
  have hm : 4 / σ * max (bore ε L k a u E) (bore ε L k a v E) ≤ U := by
    rcases le_total (bore ε L k a u E) (bore ε L k a v E) with ht | ht
    · rw [max_eq_right ht]
      exact h.magnetic
    · rw [max_eq_left ht]
      exact h.electric
  rw [bore_max ε L k a h.kick h.hybrid hp] at hm
  have he : ε = k / η / ω :=
    (eq_div_iff h.hω.ne').2 ((mul_comm ε ω).trans h.vacuum)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm h.hω.le)
  unfold bracket boreScale cusp
  rw [voltage_sq h, he]
  field_simp [h.hσ.ne', h.hη.ne', h.hk.ne', h.hL.ne', h.hω.ne']

private theorem ceiling_of_lower (h : Inputs ε L k a η ω σ U u v E s V)
    {c : ℝ} (hc : 0 < c)
    (hb : poly (k * a) c / 48 * ‖V‖ ^ 2 ≤ bracket (k * a) L E s V) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) c := by
  have hσ := h.hσ
  have hη := h.hη
  have hk := h.hk
  have ha := h.ha
  have hL := h.hL
  have hp : 0 < poly (k * a) c := by unfold poly; positivity
  have hf : 0 < 1 / σ * (π * (k * a) ^ 2 / (η * (k * L))) := by positivity
  have hl := (mul_le_mul_of_nonneg_left hb hf.le).trans (cusp_bound h)
  have hC : 0 < ceiling σ η (k * L) (k * a) c := by unfold ceiling; positivity
  apply (div_le_iff₀ (mul_pos h.hω h.hU)).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hC.le)
  unfold ceiling
  field_simp [Real.pi_pos.ne', hp.ne', hσ.ne', hη.ne', hk.ne', ha.ne', hL.ne']

theorem universal_ceiling (h : Inputs ε L k a η ω σ U u v E s V) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 12 := by
  apply ceiling_of_lower h (c := 12) (by norm_num)
  unfold bracket
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_right (by positivity)

theorem pure_ceiling (h : Inputs ε L k a η ω σ U u v E s V)
    (hpure : v = 0 ∨ u = 0) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 48 := by
  apply ceiling_of_lower h (c := 48) (by norm_num)
  have hs : s = E ∨ s = -E := by
    rw [h.hybrid, h.kick]
    rcases hpure with hv | hu
    · left; simp [hv]
    · right; simp [hu]
  have hself : phase E E = ‖E‖ ^ 2 := by
    simp only [phase, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq_parts]
    ring
  unfold bracket poly
  rw [voltage_sq h]
  rcases hs with hs | hs
  · rw [hs, hself, abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)
  · have hn : phase E (-E) = -phase E E := by simp [phase]
    rw [hs, norm_neg, hn, abs_neg, hself, abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)

theorem ceiling_ratio {t x : ℝ} (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : t ≠ 0) (hx : x ≠ 0) :
    ceiling σ η t x 48 / ceiling σ η t x 12 = poly x 12 / poly x 48 := by
  have hp : 0 < poly x 12 := by unfold poly; positivity
  have hq : 0 < poly x 48 := by unfold poly; positivity
  unfold ceiling
  field_simp [Real.pi_pos.ne', hp.ne', hq.ne', hσ, hη, ht, hx]

-- Allow kL to vary with ka, including convergence of kL to zero.
theorem ceiling_ratio_limit (t : ℝ → ℝ) (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : ∀ x : ℝ, x ≠ 0 → t x ≠ 0) :
    Tendsto (fun x => ceiling σ η (t x) x 48 / ceiling σ η (t x) x 12)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
  have hc : ContinuousAt (fun x : ℝ => poly x 12 / poly x 48) 0 := by
    unfold poly
    fun_prop (disch := norm_num)
  have hl : Tendsto (fun x : ℝ => poly x 12 / poly x 48)
      (𝓝[≠] (0 : ℝ)) (𝓝 (poly 0 12 / poly 0 48)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [show poly 0 12 / poly 0 48 = 1 / 4 by norm_num [poly]] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  exact (ceiling_ratio hσ hη (ht x hx') hx').symm

end Cavity.Dipole
