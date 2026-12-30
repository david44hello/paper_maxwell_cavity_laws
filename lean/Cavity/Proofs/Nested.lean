-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Rellich

@[expose] public section

/-! Finite dielectric interfaces. Each interface has its own measure
and orientation. Gauss–Green is applied before simplifying any stress. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress

theorem nested {X W I A : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace I] [Fintype A] (v : VolumeData X) (wall : WallData W)
    (layers : A → InterfaceData I)
    (inside : ∀ j, ∀ᵐ x ∂(layers j).surface, 0 < (layers j).inside x)
    (outside : ∀ j, ∀ᵐ x ∂(layers j).surface, 0 < (layers j).outside x)
    (eqs : ∀ᵐ x ∂v.vol, MaxwellAt (v.eps x) v.mu v.omega (v.g x)
      (v.E x) (v.H x) (v.dE x) (v.dH x))
    (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (hj : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (_energy : energyIntegrable v) (_wall : metalIntegrable wall v.mu)
    (_faces : ∀ i, layerIntegrable (layers i) v.mu)
    (gauss : metalFlux wall v.mu + ∑ i, layerFlux (layers i) v.mu =
      ∫ x, divergence v x ∂v.vol) :
    surfaceStress wall v.mu + ∑ i, interfaceStress (layers i) = 4 * stored v := by
  have hs : (∑ i, interfaceStress (layers i)) = -4 * ∑ i, layerFlux (layers i) v.mu := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => material _ _ (inside i) (outside i)
  rw [hs,metal,← mul_add,gauss,← integral_const_mul,stored,mul_div_cancel₀ _ (by norm_num)]
  apply integral_congr_ae
  filter_upwards [eqs,hg,hj] with x hx h₁ h₂
  rw [divergence,multiplier_divergence hx,h₁,h₂]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_mul,zero_div,sub_zero]
  rw [neg_mul,← mul_neg]
  exact four_mul_radial_contraction _ _ _ _

end Cavity.Rellich
