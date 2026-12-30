-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Cylindrical
public import Cavity.Proofs.Monopole

@[expose] public section

/-! The longitudinal electric component alone supplies the harmonic
budget for the cylindrical wall product and peak estimates. -/
namespace Cavity.Axial
open MeasureTheory Torus Set
noncomputable section

theorem finite {ρ : Measure ℝ} {e : Cylinder.Field} (he : Torus.finite ρ e) :
    Torus.finite ρ (onlyZ e) := by
  intro j
  by_cases h : j = 2
  · simpa only [onlyZ,h,↓reduceIte] using he 2
  · simp only [onlyZ,ite_eq_right h]
    exact MemLp.zero

theorem component {ψ : ℝ} {n : ℤ} (e : Cylinder.Field) (r : ℝ) :
    density ψ (onlyZ e) (0,n) r = ‖coeff ψ (0,n) (e r 2)‖^2 := by
  have hz : coeff ψ (0,n) (fun _ => 0) = 0 := by
    simp [coeff,UnitAddTorus.mFourierCoeff]
  unfold density onlyZ
  norm_num [Fin.sum_univ_three,hz]

theorem axial_energy {ε L a k β ψ : ℝ} {n : ℤ} (e : Cylinder.Field)
    (tm : Monopole.Sector a k (k/β)) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1)
    (rep : ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 2) = tm.ez r) :
    modes (Cylinder.radial ε L a) ψ (onlyZ e) (0,n) =
      ε * Real.pi * a^2 * L / 4 * ‖tm.ez 0‖^2 * Series.radial (argument (k*a) β) := by
  let d := (k/β)^2-k^2
  have ht : 0 ≤ d := by
    have h : k ≤ k/β := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hk.le hle)
    unfold d
    nlinarith
  have hi : (∫ r in (0:ℝ)..a, density ψ (onlyZ e) (0,n) r * r) =
      ‖tm.ez 0‖^2 * ∫ r in (0:ℝ)..a, r * Radial.u d r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro r hr
    dsimp only
    rw [component,rep r hr,(tm.norms hk hr (fun x _ => Monopole.positive ht x)).1]
    unfold d
    ring
  have hw : Radial.t d a = argument (k*a) β ^ 2 / 4 := Radial.at_velocity hb hle
  have h (x : ℝ) : PipeWeight.long (x^2/4) = Series.radial x := by
    unfold PipeWeight.long Series.radial Series.first Series.second
    rw [one_mul]
    ring
  rw [modes,Cylinder.integral_radial he hl ha,hi,Radial.long_integral,hw,h]
  ring

theorem longitudinal_floor {ε L a k β ψ Z : ℝ} {n : ℤ} (standing : Bool)
    (e h : Cylinder.Field) (tm : Monopole.Sector a k (k/β))
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1)
    (sync : axial ψ L (0,n) = k/β)
    (ef : Torus.finite (Cylinder.radial ε L a) e)
    (hs : standing = true → Cylinder.Standing (Cylinder.radial ε L a) ψ e h)
    (rep : ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 2) = tm.ez r)
    (inside : 4 * energy (Cylinder.radial ε L a) (onlyZ e) ≤ Z) :
    2 / wave standing * ε * Real.pi * a^2 * L * ‖tm.ez 0‖^2 *
      Series.radial (argument (k*a) β) ≤ Z := by
  let ρ := Cylinder.radial ε L a
  let p : Spectrum := ⟨_,nonneg ρ ψ (onlyZ e),_,integrated ρ ψ _ (finite ef),0,le_rfl⟩
  have heq : p.mode (0,n) = _ := axial_energy e tm he hl ha hk hb hle rep
  change 4 * p.bore ≤ Z at inside
  cases standing
  · norm_num [wave]
    linarith only [heq,inside,harmonic_bound p (0,n)]
  · obtain ⟨anti,hψ,b,hb',he',_⟩ := hs rfl
    have hr : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, onlyZ e r j x = b * star (onlyZ e r j x) := by
      filter_upwards [he'] with r hr
      intro j
      by_cases h : j = 2
      · simpa only [onlyZ,h,↓reduceIte] using hr 2
      · simp [onlyZ,h]
    have hj : p.mode (partner anti (0,n)) = p.mode (0,n) := by
      change modes ρ ψ _ _ = modes ρ ψ _ _
      rw [hψ,real_modes ρ L hl.ne']
      exact Floquet.paired average ρ angle (height L) L anti _ _ b hb' hr
    have hd := pair_distinct (0,n) anti L (by rw [← hψ,sync]; positivity)
    norm_num [wave]
    linarith only [heq,inside,pair_energy p _ _ hd hj]

end
end Cavity.Axial
