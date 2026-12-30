-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

noncomputable section
namespace Cavity.Shapes

open Real
open scoped Interval

/-- Agreement with the volume-integral definition of the form factor. -/
theorem shapeFactor_eq_integrals {α : Type} (I : (α → ℝ) → ℝ)
    (f : α → ℝ) {V : ℝ} (hV : 0 < V)
    (hQ : 0 < I (fun x => f x ^ 2)) :
    shapeFactor (fun g => I g / V) f =
      |I f| ^ 2 / (V * I (fun x => f x ^ 2)) := by
  rw [shapeFactor, sq_abs]
  field_simp [hV.ne', hQ.ne']

private theorem evalIntegral {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hf.intervalIntegrable a b)

/-- Linear substitution, proved by differentiating the rescaled primitive. -/
private theorem integral_scale {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f)
    (c a b : ℝ) :
    c * (∫ u in a..b, f (c * u)) = ∫ x in (c * a)..(c * b), f x := by
  have hd (u : ℝ) :
      HasDerivAt (fun t => F (c * t)) (c * f (c * u)) u := by
    rw [mul_comm c (f (c * u))]
    simpa only [Function.comp_def, mul_one] using
      (hF (c * u)).comp u ((hasDerivAt_id' u).const_mul c)
  have hc : Continuous (fun u => c * f (c * u)) := by
    fun_prop
  rw [← intervalIntegral.integral_const_mul,
    evalIntegral hd hc, evalIntegral hF hf]

/-! ### Cosine moments and the parallel-plate slab -/

theorem cosine_integral :
    (∫ x in (-(π / 2))..(π / 2), cos x) = 2 := by
  rw [evalIntegral Real.hasDerivAt_sin Real.continuous_cos,
    Real.sin_neg, Real.sin_pi_div_two]
  norm_num

private theorem cosine_sq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + sin t * cos t) / 2) (cos x ^ 2) x := by
  convert ((hasDerivAt_id' x).add
    ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).div_const 2 using 1
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem cosine_sq_integral :
    (∫ x in (-(π / 2))..(π / 2), cos x ^ 2) = π / 2 := by
  rw [evalIntegral cosine_sq_deriv (Real.continuous_cos.pow 2)]
  simp only [Real.cos_neg, Real.cos_pi_div_two]
  ring

theorem slab_mean : lineMean slabField = 2 / π := by
  have h := integral_scale Real.hasDerivAt_sin Real.continuous_cos
    (π / 2) (-1) 1
  rw [mul_neg_one, mul_one, cosine_integral] at h
  unfold lineMean slabField
  apply (eq_div_iff Real.pi_ne_zero).2
  linear_combination h

theorem slab_mean_sq :
    lineMean (fun u => slabField u ^ 2) = 1 / 2 := by
  have h := integral_scale cosine_sq_deriv (Real.continuous_cos.pow 2)
    (π / 2) (-1) 1
  rw [mul_neg_one, mul_one, cosine_sq_integral] at h
  unfold lineMean slabField
  apply mul_left_cancel₀ Real.pi_ne_zero
  linear_combination h

/-- The periodic slab with unit half-width. -/
theorem slab_shape :
    shapeFactor lineMean slabField = 8 / π ^ 2 := by
  rw [shapeFactor, slab_mean, slab_mean_sq]
  field_simp [Real.pi_ne_zero]
  ring

theorem squareMean_mul (f g : ℝ → ℝ) :
    squareMean (fun p => f p.1 * g p.2) = lineMean f * lineMean g := by
  unfold squareMean lineMean
  simp only [intervalIntegral.integral_const_mul, mul_div_assoc,
    intervalIntegral.integral_mul_const]
  ring

/-- The separable TM₁₁₀ field on the square of unit half-width. -/
theorem square_shape :
    shapeFactor squareMean squareField = 64 / π ^ 4 := by
  unfold shapeFactor squareField
  simp only [mul_pow]
  rw [squareMean_mul slabField slabField,
    squareMean_mul (fun x => slabField x ^ 2) (fun x => slabField x ^ 2),
    slab_mean, slab_mean_sq]
  field_simp [Real.pi_ne_zero]
  ring

variable {J₀ J₁ : ℝ → ℝ}

theorem BesselData.continuous₀ (h : BesselData J₀ J₁) : Continuous J₀ :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv₀ x).continuousAt

theorem BesselData.first_deriv (h : BesselData J₀ J₁) (x : ℝ) :
    HasDerivAt (fun t => t * J₁ t) (x * J₀ x) x := by
  convert (hasDerivAt_id' x).mul (h.deriv₁ x) using 1
  by_cases hx : x = 0
  · simp [hx, h.zero₁]
  · rw [ite_eq_right hx]
    field_simp [hx]
    ring

theorem BesselData.second_deriv (h : BesselData J₀ J₁) (x : ℝ) :
    HasDerivAt (fun t => t ^ 2 / 2 * (J₀ t ^ 2 + J₁ t ^ 2))
      (x * J₀ x ^ 2) x := by
  convert (((hasDerivAt_id' x).pow 2).div_const 2).mul
    (((h.deriv₀ x).pow 2).add ((h.deriv₁ x).pow 2)) using 1
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    norm_num
    field_simp [hx]
    ring

theorem BesselData.first_integral (h : BesselData J₀ J₁) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, x * J₀ x) = b * J₁ b := by
  rw [evalIntegral h.first_deriv (continuous_id.mul h.continuous₀)]
  simp

theorem BesselData.second_integral (h : BesselData J₀ J₁) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, x * J₀ x ^ 2) =
      b ^ 2 / 2 * (J₀ b ^ 2 + J₁ b ^ 2) := by
  rw [evalIntegral h.second_deriv
    (continuous_id.mul (h.continuous₀.pow 2))]
  simp

private theorem diskMean_scale {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (x * f x) x) (hf : Continuous f)
    {j : ℝ} (hj : j ≠ 0) :
    diskMean (fun r => f (j * r)) =
      2 * (∫ x in (0 : ℝ)..j, x * f x) / j ^ 2 := by
  have hs := integral_scale (f := fun x => x * f x) hF
    (continuous_id.mul hf) j 0 1
  simp only [mul_zero, mul_one, mul_assoc,
    intervalIntegral.integral_const_mul] at hs
  unfold diskMean
  apply (eq_div_iff (pow_ne_zero 2 hj)).2
  linear_combination 2 * hs

/-- Taking j to be the first positive zero j₀₁ gives the TM₀₁₀ benchmark.
The calculation applies to every positive zero with nonvanishing J₁. -/
theorem cylinder_shape (h : BesselData J₀ J₁) {j : ℝ}
    (hj : 0 < j) (hj₀ : J₀ j = 0) (hj₁ : J₁ j ≠ 0) :
    shapeFactor diskMean (fun r => J₀ (j * r)) = 4 / j ^ 2 := by
  unfold shapeFactor
  rw [diskMean_scale (f := J₀) h.first_deriv h.continuous₀ hj.ne',
    diskMean_scale (f := fun x => J₀ x ^ 2) h.second_deriv
      (h.continuous₀.pow 2) hj.ne',
    h.first_integral, h.second_integral, hj₀]
  norm_num
  field_simp [hj.ne', hj₁]
  ring

/-! ### Relative CG ratio -/

/-- Scalar consequence of the constant-support wall identity without endcaps.
Here s is the support, W and N are the magnetic and electric wall integrals,
and Z and A are the axial electric and magnetic volume integrals, respectively.
All four integrals include their material coefficients. The multiplier
identity, pure-axial electric equipartition and geometry-factor identity
are explicit physical hypotheses. -/
theorem cg_relative_ratio
    {C G η k s U W N Z A : ℝ}
    (hη : 0 < η) (hk : 0 < k) (hs : 0 < s) (hU : 0 < U)
    (hwall : s * (W - N) = 2 * (Z + A))
    (hN : N = 0) (hA : A = 0) (hZ : Z = 2 * U)
    (hG : G * W = 2 * η * k * U) :
    C * G / (η * k * s / 2) = C := by
  rw [hN, sub_zero, hA, add_zero, hZ] at hwall
  have hsat : G = η * k * s / 2 := by
    apply mul_left_cancel₀ hU.ne'
    linear_combination (s / 4) * hG - (G / 4) * hwall
  apply (div_eq_iff (by positivity : η * k * s / 2 ≠ 0)).2
  rw [hsat]

end Cavity.Shapes
