-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Jump
public import Cavity.Proofs.Stress

@[expose] public section

/-! Integrated Maxwell multiplier calculation. The bulk and surface
coordinates are separate. At the wall and at the interface, the last
axis in each local orthonormal frame is the specified outward normal.
A zero measure describes an absent face or interface. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump

noncomputable section

variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]

variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)

theorem metal (μ : ℝ) : surfaceStress wall μ = -4 * metalFlux wall μ := by
  have h := integral_neg_pec_flux wall.surface wall.eps μ wall.mult wall.en wall.ht
  rw [integral_neg, integral_div] at h
  change -(metalFlux wall μ) = surfaceStress wall μ / 4 at h
  linarith

theorem material (μ : ℝ)
    (hi : ∀ᵐ x ∂layer.surface, 0 < layer.inside x)
    (ho : ∀ᵐ x ∂layer.surface, 0 < layer.outside x) :
    interfaceStress layer = -4 * layerFlux layer μ := by
  have h := integral_neg_jump_flux layer.surface layer.inside layer.outside μ layer.mult
    layer.et layer.dn layer.h hi ho
  rw [integral_neg] at h
  have eq : -layerFlux layer μ = interfaceStress layer / 4 := by
    refine h.trans ?_
    unfold interfaceStress
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    ring
  linarith

/-- The multiplier identity, with a factor of four cleared throughout. -/
theorem multiplier (r : Regular v wall layer ends) :
    surfaceStress wall v.mu + interfaceStress layer - (∫ x, grading v x ∂v.vol) =
      -4 * (∫ x, density v x ∂v.vol) := by
  have bulk : (∫ x, divergence v x ∂v.vol) =
      (∫ x, density v x ∂v.vol) - (∫ x, grading v x ∂v.vol) / 4 := by
    rw [← integral_div, ← integral_sub r.tensor_int (r.grad_int.div_const _)]
    apply integral_congr_ae
    filter_upwards [r.equations] with x hx
    exact multiplier_divergence hx (v.mult x) (v.jac x)
  have e : endFlux ends v.mu = 0 :=
    integral_end_flux_cancel ends.area ends.eps v.mu ends.mult ends.E ends.H ends.u r.phase_unit
  rw [metal wall v.mu, material layer v.mu r.inner_pos r.outer_pos]
  linarith only [e, r.gauss, bulk]

theorem radial (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian) :
    surfaceStress wall v.mu + interfaceStress layer - (∫ x, grading v x ∂v.vol) =
      4 * stored v := by
  rw [multiplier v wall layer ends r, stored, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [jac] with x hx
  simp only [density, hx, neg_mul, ← mul_neg]
  exact four_mul_radial_contraction _ _ _ _

theorem cylindrical (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (empty : interfaceStress layer = 0)
    (hom : ∀ᵐ x ∂v.vol, v.g x = 0) :
    surfaceStress wall v.mu = 2 * longitudinal v := by
  have hg : (∫ x, grading v x ∂v.vol) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hom] with x hx
    simp [grading, hx]
  have h := multiplier v wall layer ends r
  rw [empty, hg, add_zero, sub_zero] at h
  rw [h, longitudinal, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [jac] with x hx
  simp only [density, hx, neg_mul, ← mul_neg]
  exact four_mul_cylindrical_contraction _ _ _ _

end
end Cavity.Rellich
