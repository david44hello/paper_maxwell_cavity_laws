-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.CoreSphere

@[expose] public section

/-! Radial energy of the matched two-layer TE profile. A continuous
primitive avoids any regularity assumption on the derivative at zero. -/
namespace Cavity.CoreSphere
open Real Set
noncomputable section

theorem slope_formula {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    slope k r = k * sin (k*r) - profile k r / r := by
  rw [slope,profile,sinc_of_ne_zero (mul_pos hk hr).ne']
  field_simp
  ring

theorem primitive_deriv {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (primitive k) (2 * k^2 * profile k r ^ 2) r := by
  have ds := ((hasDerivAt_id' r).const_mul k).sin
  have dp := profile_deriv hk hr
  have h := (((hasDerivAt_id' r).mul_const (k^2)).mul
      ((ds.pow 2).add (dp.pow 2))).sub ((ds.const_mul (3*k)).mul dp)
  convert h using 1
  · funext t; rfl
  simp only [Pi.pow_apply, Pi.add_apply]
  have hs : sin (k*r) = k*r*(cos (k*r) + profile k r) := by
    rw [profile, sinc_of_ne_zero (mul_pos hk hr).ne', add_sub_cancel,
      mul_div_cancel₀ _ (mul_pos hk hr).ne']
  rw [slope_formula hk hr,hs]
  field_simp
  ring

theorem primitive_boundary {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    primitive k r = r * (slope k r ^ 2 + (k^2 - 2/r^2) * profile k r ^ 2)
      - profile k r * slope k r := by
  rw [primitive, slope_formula hk hr]
  field_simp
  ring

theorem radial_integral {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * k ^ 2 * (∫ r in a..b, profile k r ^ 2) = primitive k b - primitive k a := by
  have hp : Continuous (profile k) :=
    (continuous_sinc.comp (continuous_const.mul continuous_id)).sub
      (continuous_cos.comp (continuous_const.mul continuous_id))
  have h : Continuous (primitive k) := by unfold primitive; fun_prop
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h.continuousOn
  · exact fun r hr => primitive_deriv hk (ha.trans_lt hr.1)
  · apply Continuous.intervalIntegrable
    fun_prop

theorem interface :
    primitive (2*π) 1 - primitive π 1 = 3 * π ^ 2 := by
  rw [primitive_boundary (by positivity) (by norm_num),
      primitive_boundary pi_pos (by norm_num), neg_eq_iff_eq_neg.mp matching.1,
      matching.2.1, neg_eq_iff_eq_neg.mp matching.2.2]
  ring

theorem boundary_positive {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    0 < wallEnergy R := by
  have hp : 0 < R := zero_lt_one.trans hr
  have hs : sin (π*R) ≠ 0 := by
    intro hs
    have h := sin_sq_add_cos_sq (π*R)
    rw [profile, sinc_of_ne_zero (mul_pos pi_pos hp).ne', hs, zero_div, zero_sub,
        neg_eq_zero] at hz
    norm_num [hs,hz] at h
  rw [wallEnergy,slope_formula pi_pos hp,hz,zero_div,sub_zero]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero pi_pos.ne' hs))

theorem radial_balance {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    R * wallEnergy R + 8 * π = 4 * bulkEnergy R := by
  have hc := radial_integral (by positivity : 0 < 2*π) (le_refl 0) zero_le_one
  have ho := radial_integral pi_pos zero_le_one hr.le
  rw [show primitive (2*π) 0 = 0 by simp [primitive]] at hc
  have hb : primitive π R = R * slope π R ^ 2 := by
    rw [primitive_boundary pi_pos (zero_lt_one.trans hr), hz]
    ring
  unfold wallEnergy bulkEnergy
  field_simp
  rw [mul_comm π (2:ℝ)]
  linarith only [hc, ho, hb, interface]

theorem improvement :
    ∃ R, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      0 < wallEnergy R ∧ 0 < bulkEnergy R ∧
      R * wallEnergy R + 8 * π = 4 * bulkEnergy R ∧
      ∀ η : ℝ, 0 < η → η * π * R / 2 < 2 * η * π * bulkEnergy R / wallEnergy R := by
  obtain ⟨R,hl,hr,hz,_,_,he⟩ := matched_radius
  have h := radial_balance hl hz
  have hp := boundary_positive hl hz
  exact ⟨R,hl,hr,hz,hp,(he 1 _ _ zero_lt_one hp h).1,h,fun η hη => (he η _ _ hη hp h).2⟩

end
end Cavity.CoreSphere
