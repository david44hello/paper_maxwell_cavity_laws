-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Green

@[expose] public section

/-! The Fourier coefficient in a transverse component of the cylindrical
frame. The measure on the angular and axial cell contains the averaging
factor. The radial measure contains the Jacobian, material and energy scale. -/

open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.Floquet
noncomputable section

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
  (μ : Measure X) (ρ : Measure R) (angle z : X → ℝ)

omit [MeasurableSpace X] in
theorem reverse (period : ℝ) (anti : Bool) (i : Index) (x : X) :
    kernel angle z period anti (partner anti i) x = conj (kernel angle z period anti i x) := by
  have h : phase angle z period anti (partner anti i) x = -phase angle z period anti i x := by
    rw [phase, phase, partner_negates]
    simp only [partner, Int.cast_neg]
    ring
  rw [kernel, kernel, h, ← Complex.exp_conj]
  simp

/-- A phase-real scalar satisfies f = b conjugate(f) with |b|=1.
For a magnetic quadrature field b picks up a minus sign. -/
theorem conjugate (period : ℝ) (anti : Bool) (i : Index) (f : X → ℂ)
    (b : ℂ) (hf : ∀ᵐ x ∂μ, f x = b * conj (f x)) :
    coefficient μ angle z period anti (partner anti i) f =
      b * conj (coefficient μ angle z period anti i f) := by
  unfold coefficient
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [reverse, map_mul, ← mul_assoc, ← hx]

theorem paired (period : ℝ) (anti : Bool) (i : Index)
    (f : R → Fin 3 → X → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hf : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂μ, f r j x = b * conj (f r j x)) :
    harmonic μ ρ angle z period anti f (partner anti i) =
      harmonic μ ρ angle z period anti f i := by
  unfold harmonic
  apply integral_congr_ae
  filter_upwards [hf] with r hr
  apply Finset.sum_congr rfl
  intro j _
  rw [conjugate μ angle z period anti i (f r j) b (hr j)]
  simp [hb]

theorem standing (period : ℝ) (anti : Bool) (i : Index) (m : Cell)
    (e h : R → Fin 3 → X → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0)
    (he : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂μ, e r j x = b * conj (e r j x))
    (hh : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂μ, h r j x = -b * conj (h r j x))
    (ρh : Measure R) (hac : ρh ≪ ρ)
    (ue : m.electric.mode = harmonic μ ρ angle z period anti e)
    (uh : m.magnetic.mode = harmonic μ ρh angle z period anti h) :
    4 * max (m.electric.mode i) (m.magnetic.mode i) ≤ m.energy := by
  apply doubled m i anti period hk
  · rw [ue]
    exact paired μ ρ angle z period anti i e b hb he
  · rw [uh]
    exact paired μ ρh angle z period anti i h (-b) (by simpa) (hac.ae_le hh)

end
end Cavity.Floquet
