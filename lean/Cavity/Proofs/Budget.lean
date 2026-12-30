-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Acceleration
public import Cavity.Proofs.Dipole
public import Cavity.Proofs.Floquet

@[expose] public section

/-! A linearly polarized dipole generally uses two angular indices.
For a real standing wave one must retain four distinct indices before
applying the bound to each of the two field energies separately. -/

namespace Cavity.Dipole

theorem projection_budget (p : Spectrum) (n : ℤ) (standing : Bool) (power : ℝ)
    (part : power ≤ p.mode (1,n) + p.mode (-1,n))
    (pairing : standing = true → ∃ r : ℤ, n ≠ r ∧
      p.mode (1,r) = p.mode (-1,n) ∧ p.mode (-1,r) = p.mode (1,n)) :
    4 / wave standing * power ≤ 2 * p.total := by
  have hu := bore_le_total p
  have hne : (1 : ℤ) ≠ -1 := by decide
  cases standing
  · have hb := sum_le_hasSum ({(1,n),(-1,n)} : Finset Index)
      (fun i _ => p.nonneg i) p.parseval
    simp [hne] at hb
    norm_num [wave]
    linarith
  · obtain ⟨r,hr,h₁,h₂⟩ := pairing rfl
    have hb := sum_le_hasSum ({(1,n),(-1,n),(1,r),(-1,r)} : Finset Index)
      (fun i _ => p.nonneg i) p.parseval
    simp [hr,h₁,h₂] at hb
    norm_num [wave]
    linarith

theorem partner_budget (p : Spectrum) (n : ℤ) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period (0,n) ≠ 0)
    (h : ∀ i, p.mode (partner anti i) = p.mode i) :
    ∃ r : ℤ, n ≠ r ∧ p.mode (1,r) = p.mode (-1,n) ∧ p.mode (-1,r) = p.mode (1,n) := by
  refine ⟨-n - (if anti then 1 else 0), ?_, ?_, ?_⟩
  · simpa [partner] using pair_distinct (0,n) anti period hk
  · simpa [partner] using h (-1,n)
  · simpa [partner] using h (1,n)

theorem from_projection (m : Cell) (n : ℤ) (standing : Bool)
    {ε L k a η : ℝ} (u v : ℂ)
    (hε : 0 < ε) (hL : 0 < L) (hk : 0 < k) (ha : 0 < a) (hη : 0 < η)
    (hU : 0 < m.energy) (vac : m.omega * ε = k / η)
    (electric : bore ε L k a u (u-v) ≤ m.electric.mode (1,n) + m.electric.mode (-1,n))
    (magnetic : bore ε L k a v (u-v) ≤ m.magnetic.mode (1,n) + m.magnetic.mode (-1,n))
    (backward : standing = true → ∃ anti : Bool,
      axial (if anti then Real.pi else 0) L (0,n) ≠ 0 ∧
      (∀ i, m.electric.mode (partner anti i) = m.electric.mode i) ∧
      (∀ i, m.magnetic.mode (partner anti i) = m.magnetic.mode i)) :
    Inputs ε L k a η m.omega (wave standing) m.energy u v (u-v) (u+v) ((L:ℂ)*(u-v)) := by
  refine ⟨hε,hL,hk,ha,hη,m.positive,wave_pos standing,hU,rfl,rfl,vac,rfl,?_,?_⟩
  · rw [energy_eq]
    apply projection_budget _ n _ _ electric
    intro hs
    obtain ⟨b,hb,he,_⟩ := backward hs
    exact partner_budget _ n b L hb he
  · rw [energy_eq,balance m]
    apply projection_budget _ n _ _ magnetic
    intro hs
    obtain ⟨b,hb,_,hh⟩ := backward hs
    exact partner_budget _ n b L hb hh

end Cavity.Dipole
