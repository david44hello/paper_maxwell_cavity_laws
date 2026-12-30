-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

/-! Order estimates for the wall, the interface and the volume.
All three may live on different measure spaces. -/

open MeasureTheory
namespace Cavity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem weight_lower {h f : X → ℝ} {lo : ℝ}
    (hl : ∀ᵐ x ∂μ, lo ≤ h x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (i : Integrable f μ) (iw : Integrable (fun x => h x * f x) μ) :
    lo * (∫ x, f x ∂μ) ≤ ∫ x, h x * f x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (i.const_mul _) iw
  filter_upwards [hl, hf] with x hx hx'
  exact mul_le_mul_of_nonneg_right hx hx'

theorem weight_upper {h f : X → ℝ} {hi : ℝ}
    (hu : ∀ᵐ x ∂μ, h x ≤ hi) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (i : Integrable f μ) (iw : Integrable (fun x => h x * f x) μ) :
    (∫ x, h x * f x ∂μ) ≤ hi * ∫ x, f x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae iw (i.const_mul _)
  filter_upwards [hu, hf] with x hx hx'
  exact mul_le_mul_of_nonneg_right hx hx'

theorem graded_estimate {q e : X → ℝ} {α U : ℝ}
    (hq : ∀ᵐ x ∂μ, -q x ≤ α) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (i : Integrable e μ) (iw : Integrable (fun x => q x * e x) μ)
    (equip : (∫ x, e x ∂μ) = 2 * U) :
    -2 * α * U ≤ ∫ x, q x * e x ∂μ := by
  have h : ∀ᵐ x ∂μ, -α ≤ q x := by
    filter_upwards [hq] with x hx
    linarith
  have hb := weight_lower h he i iw
  rw [equip] at hb
  linarith

theorem incident_nonneg {h e : X → ℝ}
    (hs : ∀ᵐ x ∂μ, 0 ≤ h x) (he : ∀ᵐ x ∂μ, 0 ≤ e x) :
    0 ≤ ∫ x, h x * e x ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [hs, he] with x hx hy
  exact mul_nonneg hx hy

theorem reentrant {h e : X → ℝ} (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (neg : (∫ x, h x * e x ∂μ) < 0) :
    ∃ x, h x < 0 ∧ 0 < e x := by
  by_contra! hn
  apply neg.not_ge
  apply integral_nonneg_of_ae
  filter_upwards [he] with x hx
  rcases lt_or_ge (h x) 0 with hh | hh
  · exact mul_nonneg_of_nonpos_of_nonpos hh.le (hn x hh)
  · exact mul_nonneg hh hx

/-- The smooth electric coefficient q above is the logarithmic radial derivative.
For a jump, the sign and equality locus instead depend on the two interface traces. -/
theorem interface_zero {s t d : X → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (ht : ∀ᵐ x ∂μ, 0 ≤ t x) (hd : ∀ᵐ x ∂μ, 0 ≤ d x)
    (i : Integrable (fun x => s x * (t x + d x / (a*b))) μ) :
    (∫ x, s x * (t x + d x / (a*b)) ∂μ) = 0 ↔
      ∀ᵐ x ∂μ, 0 < s x → t x = 0 ∧ d x = 0 := by
  have h : 0 ≤ᵐ[μ] fun x => s x * (t x + d x / (a*b)) := by
    filter_upwards [hs, ht, hd] with x hx hy hz
    change 0 ≤ s x * (t x + d x / (a*b))
    positivity
  rw [integral_eq_zero_iff_of_nonneg_ae h i]
  constructor
  · intro eq
    filter_upwards [eq, ht, hd] with x hx hy hz hpos
    change s x * (t x + d x / (a*b)) = 0 at hx
    have he := (mul_eq_zero.mp hx).resolve_left hpos.ne'
    have hn : 0 ≤ d x / (a*b) := by positivity
    have hd0 : d x / (a*b) = 0 := by linarith
    exact ⟨by linarith, (div_eq_zero_iff.mp hd0).resolve_right (mul_pos ha hb).ne'⟩
  · intro eq
    filter_upwards [eq, hs] with x hx hn
    change s x * (t x + d x / (a*b)) = 0
    rcases hn.eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · simp [(hx hp).1, (hx hp).2]

theorem peak_integral {h m : X → ℝ} {b μ₀ V : ℝ}
    (hs : ∀ᵐ x ∂μ, 0 ≤ h x) (hm : ∀ᵐ x ∂μ, μ₀ * m x ≤ b ^ 2)
    (ih : Integrable h μ) (iw : Integrable (fun x => h x * m x) μ)
    (flux : (∫ x, h x ∂μ) = 2 * V) :
    μ₀ * (∫ x, h x * m x ∂μ) ≤ 2 * V * b ^ 2 := by
  rw [← flux, ← integral_const_mul, ← integral_mul_const]
  apply integral_mono_ae (iw.const_mul _) (ih.mul_const _)
  filter_upwards [hs, hm] with x hx hy
  calc
    _ = h x * (μ₀ * m x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hx

/-- Integral Cauchy–Schwarz against the constant function by subtracting the
mean from the pointwise norm. This also applies to complex Bloch fields. -/
theorem volume_bound [IsFiniteMeasure μ] {z : X → ℂ} (hv : 0 < μ.real Set.univ)
    (i : Integrable (fun x => ‖z x‖) μ)
    (i2 : Integrable (fun x => ‖z x‖ ^ 2) μ) :
    ‖∫ x, z x ∂μ‖ ^ 2 ≤ μ.real Set.univ * (∫ x, ‖z x‖ ^ 2 ∂μ) := by
  let V := μ.real Set.univ
  let A := ∫ x, ‖z x‖ ∂μ
  have hn := norm_integral_le_integral_norm (μ := μ) z
  have quad : 0 ≤ ∫ x, (V ^ 2 * ‖z x‖ ^ 2 - (2 * V * A) * ‖z x‖) + A ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ V ^ 2 * ‖z x‖ ^ 2 - 2 * V * A * ‖z x‖ + A ^ 2
    nlinarith [sq_nonneg (V * ‖z x‖ - A)]
  have li : Integrable (fun x => V ^ 2 * ‖z x‖ ^ 2 - (2 * V * A) * ‖z x‖) μ :=
    (i2.const_mul _).sub (i.const_mul _)
  rw [integral_add li (integrable_const (A^2)),
      integral_sub (i2.const_mul (V^2)) (i.const_mul (2*V*A)), integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul] at quad
  have q : A ^ 2 ≤ V * (∫ x, ‖z x‖ ^ 2 ∂μ) := by
    apply le_of_mul_le_mul_left _ hv
    change 0 ≤ V ^ 2 * _ - (2 * V * A) * A + V * A ^ 2 at quad
    change V * A ^ 2 ≤ V * (V * _)
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans q

end Cavity
