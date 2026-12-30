-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Dipole
public import Cavity.Proofs.Stress

@[expose] public section

/-! A synchronous dipole mode in Cartesian coordinates. The common
factor exp(ikz) is removed. Fields are in impedance-normalized units. -/

namespace Cavity.Mode
open Stress Real
noncomputable section

theorem maxwell (k : ℝ) (u v x y : ℂ) :
    MaxwellAt 1 1 k 0 (electric k u v x y) (magnetic k u v x y)
      (electricJet k u v x y) (magneticJet k u v x y) := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [curl, cyclicPair, electricJet, electric, magnetic, quad] <;>
      ring_nf
    simp [Complex.I_sq]
    ring
  · intro i
    fin_cases i <;>
      norm_num [curl, cyclicPair, magneticJet, electric, magnetic, quad] <;>
      ring_nf
    simp [Complex.I_sq]
    ring
  · norm_num [weightedDiv, fieldDiv, Fin.sum_univ_three, electricJet, electric, quad]
    ring_nf
    simp [Complex.I_sq]
  · norm_num [fieldDiv, Fin.sum_univ_three, magneticJet, magnetic, quad]
    ring_nf
    simp [Complex.I_sq]

theorem field_derivatives (k : ℝ) (u v x y : ℂ) (i : Fin 3) :
    HasDerivAt (fun t => electric k u v t y i) (electricJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => electric k u v x t i) (electricJet k u v x y 1 i) y ∧
    HasDerivAt (fun t => magnetic k u v t y i) (magneticJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => magnetic k u v x t i) (magneticJet k u v x y 1 i) y := by
  let q := quad k u v
  have hlin (b t : ℂ) : HasDerivAt (fun a => b * a) b t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul b
  have hquad (a b x y : ℂ) : HasDerivAt (fun t => a + b * (t^2 - y^2)) (2 * b * x) x := by
    have d := ((((hasDerivAt_id' x).pow 2).sub_const (y^2)).const_mul b).const_add a
    convert d using 1
    norm_num [Pi.pow_apply]
    ring
  have hsub (a b x y : ℂ) : HasDerivAt (fun t => a + b * (x^2 - t^2)) (-2 * b * y) y := by
    have d := ((((hasDerivAt_id' y).pow 2).const_sub (x^2)).const_mul b).const_add a
    convert d using 1
    norm_num [Pi.pow_apply]
    ring
  fin_cases i
  · exact ⟨hquad u q x y, hsub u q x y, (hlin (-2*q) x).mul_const y, hlin (-2*q*x) y⟩
  · exact ⟨(hlin (2*q) x).mul_const y, hlin (2*q*x) y, hquad v q x y, hsub v q x y⟩
  · exact ⟨hlin _ x, hasDerivAt_const _ _, hasDerivAt_const _ _, hlin _ y⟩

theorem kick (k : ℝ) (u v : ℂ) :
    electric k u v 0 0 0 - magnetic k u v 0 0 1 = u-v ∧
    HasDerivAt (fun x => electric k u v x 0 2) (Complex.I * k * (u-v)) 0 := by
  refine ⟨by simp [electric, magnetic], ?_⟩
  exact (field_derivatives k u v 0 0 2).1

theorem angular_integral (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      (‖w + d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * cos θ ^ 2 +
        ‖w - d‖ ^ 2 * sin θ ^ 2) = Dipole.angular k r w p := by
  intro d
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero, Dipole.angular, d]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

theorem angular_magnetic (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      ‖w + d‖ ^ 2 * cos θ ^ 2 +
      (‖w - d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * sin θ ^ 2) =
      Dipole.angular k r w p := by
  intro d
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero, Dipole.angular, d]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

end
end Cavity.Mode
