-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Graded
public import Cavity.Proofs.Rellich
public import Cavity.Proofs.Wall

@[expose] public section

/-! Pass from the unsimplified Green formula and pointwise support
bounds to estimates on measured surface moments. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump Graded
noncomputable section

variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)
  {η k lo hi : ℝ}

theorem surface_split (s : Measured v wall lo hi) :
    surfaceStress wall v.mu = Mh v wall - Eh wall := by
  unfold Mh Eh
  rw [← integral_sub s.mhi s.ehi]
  unfold surfaceStress
  apply integral_congr_ae
  filter_upwards with x
  exact mul_sub _ _ _

theorem moments (s : Measured v wall lo hi) :
    lo * M v wall ≤ Mh v wall ∧ Mh v wall ≤ hi * M v wall ∧
    lo * (∫ x, electric wall x ∂wall.surface) ≤ Eh wall ∧ 0 ≤ Eh wall := by
  have mag : ∀ᵐ x ∂wall.surface, 0 ≤ magnetic v wall x := by
    filter_upwards with x
    have := s.mu_pos
    unfold magnetic tanSq
    positivity
  have elec : ∀ᵐ x ∂wall.surface, 0 ≤ electric wall x := by
    filter_upwards [s.eps_pos] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have hs : ∀ᵐ x ∂wall.surface, 0 ≤ support wall x := by
    filter_upwards [s.lower] with x hx
    exact s.low.trans hx
  exact ⟨weight_lower s.lower mag s.mi s.mhi, weight_upper s.upper mag s.mi s.mhi,
    weight_lower s.lower elec s.ei s.ehi, incident_nonneg hs elec⟩

theorem radial_data (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian) :
    ∃ d : Radial η k lo hi, d.U = stored v ∧ d.M = M v wall ∧ d.Mh = Mh v wall ∧
      d.Eh = Eh wall ∧ d.J = interfaceStress layer ∧ d.grad = (∫ x, grading v x ∂v.vol) ∧
      d.G = Wall.geometric η k (stored v) (M v wall) := by
  have h := radial v wall layer ends r jac
  rw [surface_split v wall s] at h
  obtain ⟨hl,hu,_,he⟩ := moments v wall s
  exact ⟨⟨stored v, M v wall, Mh v wall, Eh wall, interfaceStress layer,
    (∫ x, grading v x ∂v.vol), Wall.geometric η k (stored v) (M v wall),
    hη, hk, s.U_pos, s.low, s.high, hl, hu, he, h, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quantum {t er R : ℝ} (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (ht : 0 < t) (her : 0 < er) (hr : hi ≤ R) :
    0 < M v wall ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 /
      (1 + lo * er / (2*t) * Wall.participation t er (stored v)
        (∫ x, electric wall x ∂wall.surface)) ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * R / 2 := by
  have grad0 : (∫ x, grading v x ∂v.vol) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    simp [grading,hx]
  have h := radial v wall layer ends r jac
  rw [surface_split v wall s, hj, grad0, add_zero, sub_zero] at h
  obtain ⟨_,hu,hl,he⟩ := moments v wall s
  have hm : 0 < M v wall := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos s.high.le hn, s.U_pos]
  have he' : 0 ≤ ∫ x, electric wall x ∂wall.surface := by
    apply integral_nonneg_of_ae
    filter_upwards [s.eps_pos] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have b := Wall.frontier hη hk s.U_pos hm ht her he' s.low hr hu hl h
  exact ⟨hm,b.2.1,b.2.1.trans b.2.2⟩

theorem liner_bound {ei eo : ℝ} (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (hg : ∀ᵐ x ∂v.vol, v.g x = 0) (hi' : 0 < ei) (hl : ei ≤ eo)
    (hin : ∀ᵐ x ∂layer.surface, layer.inside x = ei)
    (hout : ∀ᵐ x ∂layer.surface, layer.outside x = eo)
    (star : ∀ᵐ x ∂layer.surface, 0 ≤ layer.mult x none) :
    0 < M v wall ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 /
      (1 + Eh wall / (4 * stored v) + |interfaceStress layer| / (4 * stored v)) ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 := by
  obtain ⟨d,hu,hm,_,he,hj,hd,hg'⟩ := radial_data v wall layer ends hη hk s r jac
  let A := ∫ x, layer.mult x none *
    (tanSq (layer.et x) + ‖layer.dn x‖ ^ 2 / (ei * eo)) ∂layer.surface
  have ho := hi'.trans_le hl
  have ha : 0 ≤ A := by
    apply integral_nonneg_of_ae
    filter_upwards [star] with x hx
    apply mul_nonneg hx
    unfold tanSq
    positivity
  have flat : d.grad = 0 := by
    rw [hd]
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    simp [grading,hx]
  have jump_eqn : d.J = (ei - eo) * A := by
    rw [hj]
    unfold A interfaceStress
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hin,hout] with x hx hy
    rw [hx,hy]
    ring
  let layers : Layers d := ⟨ei,eo,A,hi',ho,ha,flat,jump_eqn⟩
  obtain ⟨hp,hb,hc⟩ := layers.liner hl
  rw [← hm] at hg' ⊢
  rw [← hg', ← hu, ← he, ← hj]
  exact ⟨hp,hb,hb.trans hc⟩

end
end Cavity.Rellich
