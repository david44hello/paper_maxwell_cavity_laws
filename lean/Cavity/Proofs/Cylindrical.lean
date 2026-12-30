-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Measured
public import Cavity.Proofs.Series

@[expose] public section

/-! Cylindrical multiplier applied to a vacuum cavity. The following
estimates use the measured longitudinal energy without dropping the
nonnegative electric stress term in the peak bound. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress

variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)
  {η k hi : ℝ}

theorem cylinder_moments (s : Measured v wall 0 hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0) :
    Mh v wall - Eh wall = 2 * longitudinal v ∧
    2 * longitudinal v + Eh wall ≤ hi * M v wall ∧ 0 ≤ Eh wall := by
  have h := cylindrical v wall layer ends r jac hj hg
  rw [surface_split v wall s] at h
  obtain ⟨_,hu,_,he⟩ := moments v wall s
  exact ⟨h,by linarith,he⟩

theorem form_ceiling [IsFiniteMeasure v.vol] {ε : ℝ}
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (hε : 0 < ε) (hvac : ∀ᵐ x ∂v.vol, v.eps x = ε)
    (hη : 0 < η) (hk : 0 < k) (hm : 0 < M v wall)
    (hv : 0 < v.vol.real Set.univ)
    (i : Integrable (fun x => ‖v.E x 2‖) v.vol)
    (i2 : Integrable (fun x => ‖v.E x 2‖ ^ 2) v.vol)
    (iz : Integrable (fun x => v.eps x * Complex.normSq (v.E x 2) +
        v.mu * Complex.normSq (v.H x 2)) v.vol) :
    ε * ‖∫ x, v.E x 2 ∂v.vol‖ ^ 2 / (v.vol.real Set.univ * (2 * stored v)) *
      Wall.geometric η k (stored v) (M v wall) ≤ η*k*hi/2 := by
  obtain ⟨_,hu,he⟩ := cylinder_moments v wall layer ends s r jac hj hg
  have hcs := volume_bound (μ := v.vol) (z := fun x => v.E x 2) hv i i2
  have hl : ε * (∫ x, ‖v.E x 2‖ ^ 2 ∂v.vol) ≤ longitudinal v := by
    rw [← integral_const_mul]
    apply integral_mono_ae (i2.const_mul _) iz
    filter_upwards [hvac] with x hx
    rw [hx, Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg s.mu_pos.le (Complex.normSq_nonneg _))
  have hw : 2 * (ε * (∫ x, ‖v.E x 2‖ ^ 2 ∂v.vol)) ≤ hi * M v wall := by linarith
  have hU := s.U_pos
  unfold Wall.geometric
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hcs hε.le,
    mul_le_mul_of_nonneg_left hw hv.le]

theorem acceleration_product {ε a L x : ℝ} {A : ℂ} (standing : Bool)
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ y ∂v.vol, v.jac y = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ y ∂v.vol, v.g y = 0)
    (hη : 0 < η) (hm : 0 < M v wall) (hL : 0 < L) (ha : 0 < a)
    (hω : 0 < v.omega) (hx : 0 ≤ x) (vacuum : ε * η * v.omega = k)
    (bore : 2 / wave standing * ε * Real.pi * a^2 * L * ‖A‖^2 * Series.radial x ≤
      longitudinal v) :
    Wall.geometric η k (stored v) (M v wall) * (‖(L : ℂ) * A‖^2 / (v.omega * stored v)) ≤
      wave standing * η^2 * L * hi / (2 * Real.pi * a^2 * Series.radial x) := by
  obtain ⟨h,_,he⟩ := cylinder_moments v wall layer ends s r jac hj hg
  have hu := (moments v wall s).2.1
  have hp : 0 < Series.radial x := lt_of_lt_of_le zero_lt_one (Series.modified.one_le_A hx)
  exact (Wall.shunt_product hη s.U_pos hm hL ha hω (wave_pos standing) hp vacuum bore hu he
    (le_refl (0:ℝ)) (by simpa using h) (le_refl hi)).1

theorem magnetic_floor {ε a L x b c V : ℝ} {A : ℂ} (standing : Bool)
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ y ∂v.vol, v.jac y = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ y ∂v.vol, v.g y = 0)
    (hV : 0 < V) (hc : 0 < c) (hA : A ≠ 0) (vacuum : v.mu * ε * c^2 = 1)
    (bore : 2 / wave standing * ε * Real.pi * a^2 * L * ‖A‖^2 * Series.radial x ≤
      longitudinal v)
    (vacWall : ∀ᵐ y ∂wall.surface, wall.eps y = ε)
    (peak : ∀ᵐ y ∂wall.surface, v.mu * magnetic v wall y ≤ b^2)
    (hs : Integrable (support wall) wall.surface)
    (flux : (∫ y, support wall y ∂wall.surface) = 2*V) :
    2 / (wave standing * c^2) * (Real.pi*a^2*L/V) * Series.radial x +
      1 / c^2 * ((∫ y, support wall y * ‖wall.en y‖^2 ∂wall.surface) /
        (2 * V * ‖A‖^2)) ≤ b^2 / ‖A‖^2 := by
  have h := (cylinder_moments v wall layer ends s r jac hj hg).1
  have he : Eh wall = ε * (∫ y, support wall y * ‖wall.en y‖^2 ∂wall.surface) := by
    rw [← integral_const_mul, Eh]
    apply integral_congr_ae
    filter_upwards [vacWall] with y hy
    simp only [electric, hy]
    ring
  rw [he] at h
  have hp := peak_integral s.lower peak hs s.mhi flux
  exact Wall.peak_bound hV s.mu_pos hc (norm_pos_iff.mpr hA) (wave_pos standing)
    vacuum bore hp (le_refl (0:ℝ)) (by simpa [Mh] using h)

end Cavity.Rellich
