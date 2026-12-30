-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

/-! Finite trapped mode. The frequency coordinate y is translated by k₀,
so the two functions F(y) and W(y) refer to k_z = y + k₀. Both Fourier
pairings below clear the common factor 2π in the measure. -/
open Real Set MeasureTheory
namespace Cavity.FinitePipe
noncomputable section

theorem sinc_product (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]

theorem window_bounds {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (y : ℝ) :
    |window L δ y| ≤ L + δ ∧ y ^ 2 * |window L δ y| ≤ 4 / δ := by
  constructor
  · unfold window
    rw [abs_mul, abs_mul, abs_of_pos (add_pos hL hd)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _))
  · have he : y ^ 2 * window L δ y * δ =
        4 * sin ((L + δ) * y / 2) * sin (δ * y / 2) := by
      rw [← sinc_product, ← sinc_product, window]
      ring
    have he' := congrArg abs he
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_nonneg (sq_nonneg _),
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at he'
    rw [le_div_iff₀ hd, he']
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))

variable {W : ℝ → ℝ} (w : Weight W)

theorem cubic {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (y : ℝ) (hy : 1 ≤ |y|) :
    |y| ^ 3 * (window L δ y ^ 2 / W y) ≤ 2 * w.C * (4 / δ) ^ 2 := by
  have a := (window_bounds hL hd y).2
  have a2 := pow_le_pow_left₀ (by positivity) a 2
  have h : 1 / W y ≤ 2 * w.C * |y| :=
    (w.growth y).trans (by nlinarith [w.Cpos])
  calc
    _ = (|y| ^ 3 * window L δ y ^ 2) * (1 / W y) := by ring
    _ ≤ (|y| ^ 3 * window L δ y ^ 2) * (2 * w.C * |y|) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * w.C * (y ^ 2 * |window L δ y|) ^ 2 := by
      rw [mul_pow (y^2), sq_abs, ← sq_abs y]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by have := w.Cpos; positivity)

include w in
theorem cost_integrable {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) :
    Integrable (fun y => window L δ y ^ 2 / W y) := by
  let B := L + δ + 4 / δ
  have hp := w.Cpos
  have hc : Continuous (fun y => window L δ y ^ 2 / W y) := by
    have hw := w.cont
    have h (u : ℝ) : Continuous (fun y => sinc (u*y/2)) :=
      continuous_sinc.comp (by fun_prop : Continuous (fun y : ℝ => u*y/2))
    have hx : Continuous (window L δ) := (continuous_const.mul (h (L+δ))).mul (h δ)
    exact (hx.pow 2).div hw (fun y => (w.pos y).ne')
  apply (integrable_inv_one_add_sq.const_mul (2 * w.C * B ^ 2)).mono'
    hc.aestronglyMeasurable
  filter_upwards with y
  have hw := w.pos y
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ window L δ y ^ 2 / W y), ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)]
  obtain ⟨ha,hb⟩ := window_bounds hL hd y
  have h : (1 + y ^ 2) * |window L δ y| ≤ B := by unfold B; linarith
  have h1 : 1 + |y| ≤ 2 * (1 + y ^ 2) := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have h2 := (w.growth y).trans (mul_le_mul_of_nonneg_left h1 hp.le)
  calc
    _ = (window L δ y ^ 2 * (1 + y ^ 2)) * (1 / W y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * w.C * ((1 + y ^ 2) * |window L δ y|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)

/-- Completing the square against arbitrary multiples of the trace avoids
any assertion that the unweighted Fourier trace belongs to L². -/
theorem weighted (F : ℝ → ℂ) (g : ℝ → ℝ)
    (hp : ∀ y, 0 < W y)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (hg : Integrable (fun y => g y ^ 2 / W y))
    {A : ℝ} (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A) :
    ‖∫ y, F y * (g y : ℂ)‖ ^ 2 ≤ A * (∫ y, g y ^ 2 / W y) := by
  let n := ‖∫ y, F y * (g y : ℂ)‖
  have hn : 0 ≤ n := norm_nonneg _
  have bd : ‖∫ y, ((2*n*A : ℝ) : ℂ) * (F y * (g y : ℂ))‖ ≤
      ∫ y, n ^ 2 * (W y * ‖F y‖ ^ 2) + A ^ 2 * (g y ^ 2 / W y) := by
    have hi : Integrable (fun y => n ^ 2 * (W y * ‖F y‖ ^ 2) + A ^ 2 * (g y ^ 2 / W y)) :=
      (hf.const_mul _).add (hg.const_mul _)
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    have hy := hp y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 2*n*A by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    field_simp
    nlinarith only [sq_nonneg (n * W y * ‖F y‖ - A * |g y|),
      congrArg (fun z => A ^ 2 * z) (sq_abs (g y))]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 2*n*A by positivity),
    integral_add (hf.const_mul (n^2)) (hg.const_mul (A^2)), integral_const_mul,
    integral_const_mul] at bd
  change 2 * n * A * n ≤ _ at bd
  change n ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ ha
  linarith only [bd, mul_le_mul_of_nonneg_left hb (sq_nonneg n)]

include w in
theorem ceiling {L ω ε I₀ U : ℝ} {V : ℂ} (F : ℝ → ℂ)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hi : 0 < I₀) (hu : 0 < U)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (energy : ε / 2 * ((∫ y, W y * ‖F y‖ ^ 2) / (2 * π)) ≤ U)
    (trace : ∀ δ, 0 < δ → (∫ y, F y * (window L δ y : ℂ)) =
      ((2 * π * I₀ : ℝ) : ℂ) * V) :
    ‖V‖ ^ 2 / (ω * U) ≤ sInf (cost L ω ε I₀ W '' Ioi 0) ∧
    sInf (cost L ω ε I₀ W '' Ioi 0) ≤ cost L ω ε I₀ W 1 := by
  have hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ 4 * π * U / ε := by
    field_simp at energy ⊢
    linarith
  have lower : ∀ x ∈ cost L ω ε I₀ W '' Ioi 0, ‖V‖ ^ 2 / (ω * U) ≤ x := by
    rintro _ ⟨δ,hd,rfl⟩
    have h := weighted F (window L δ) w.pos hf (cost_integrable w hl hd) (by positivity) hb
    rw [trace δ hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
    unfold cost
    field_simp at h ⊢
    nlinarith only [h]
  have hmem : cost L ω ε I₀ W 1 ∈ cost L ω ε I₀ W '' Ioi 0 := ⟨1, by simp, rfl⟩
  exact ⟨le_csInf ⟨_,hmem⟩ lower, csInf_le ⟨_,lower⟩ hmem⟩

end
end Cavity.FinitePipe
