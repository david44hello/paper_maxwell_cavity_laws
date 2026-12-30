-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Inductance
public import Cavity.Proofs.PipeEnergy

@[expose] public section

open Filter Real Set
open scoped Topology RealInnerProductSpace

namespace Cavity.HOM
noncomputable section

/-- The positive-frequency eigenbasis is on the source's positive subspace.
Here the source is divided by its current or its dipole moment, and the
potential is divided by the same real constant. -/
theorem spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ℕ ℝ E) (j a : E)
    (μ : ℝ) (κ : ℕ → ℝ)
    (coeff : ∀ n, ⟪e n,a⟫ = μ * ⟪e n,j⟫ / κ n ^ 2) :
    HasSum (fun n => μ * ⟪j,e n⟫ ^ 2 / κ n ^ 2) ⟪j,a⟫ := by
  convert e.hasSum_inner_mul_inner j a using 1
  funext n
  rw [coeff, real_inner_comm (e n) j]
  ring

theorem shunt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ℕ ℝ E) (j a : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (_hc : 0 < c) (hε : 0 < ε) (vac : μ * ε * c ^ 2 = 1)
    (coeff : ∀ n, ⟪e n,a⟫ = μ * ⟪e n,j⟫ / (ω n / c) ^ 2) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n) (2 * ⟪j,a⟫) := by
  convert (spectral e j a μ (fun n => ω n / c) coeff).mul_left 2 using 1
  funext n
  have := hω n
  field_simp
  ring_nf
  grind

namespace Family
variable {a μ : ℝ} {V H W K Z T : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (p : Family a μ V H W K Z T)

theorem constant {b r : ℝ} (hb : b ∈ Ioo 0 a) (hr : r ∈ Ioo 0 a) :
    p.excess b = p.excess r :=
  p.intoCell.radius_independence p.mu_pos
    (fun t => p.j t) (fun t => p.small t) (fun t => p.J t) (fun t => p.cell t)
    (fun t => p.weakSmall t t.property) (fun t => p.weakCell t t.property)
    (fun t => p.support t t.property)
    (fun t s h => p.cutoff t t.property s s.property h) ⟨b,hb⟩ ⟨r,hr⟩

theorem bounds {b : ℝ} (hb : b ∈ Ioo 0 a) :
    0 ≤ p.excess b ∧ p.excess b ≤ ⟪p.largeJ b,p.large b⟫ - ⟪p.j b,p.small b⟫ :=
  ⟨sub_nonneg.mpr (p.intoCell.monotonicity p.mu_pos (p.support b hb)
    (p.weakSmall b hb) (p.weakCell b hb)),
    by
      unfold excess
      exact sub_le_sub (p.intoLarge.monotonicity p.mu_pos (p.outer b hb)
        (p.weakCell b hb) (p.weakLarge b hb)) (le_refl _)⟩

theorem limit {b : ℝ} (hb : b ∈ Ioo 0 a) :
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  apply tendsto_const_nhds.congr'
  have hl : ∀ᶠ b in 𝓝[>] (0:ℝ), b < a :=
    (eventually_lt_nhds p.a_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hl] with r hr ha
  exact p.constant hb ⟨hr, ha⟩

theorem monopole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * log (R/a) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  refine ⟨(p.bounds hb).1, (p.bounds hb).2.trans_eq ?_, p.limit hb⟩
  have hR := p.a_pos.trans_le ha
  rw [smallPair, largePair, PipeEnergy.monopole_pairing μ L b a hb.1 hb.2,
    PipeEnergy.monopole_pairing μ L b R hb.1 (hb.2.trans_le ha),
    Real.log_div hR.ne' hb.1.ne', Real.log_div p.a_pos.ne' hb.1.ne',
    Real.log_div hR.ne' p.a_pos.ne']
  ring

theorem dipole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * (1 / a ^ 2 - 1 / R ^ 2) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  refine ⟨(p.bounds hb).1, (p.bounds hb).2.trans_eq ?_, p.limit hb⟩
  rw [smallPair, largePair, PipeEnergy.dipole_pairing μ L b a hb.1 hb.2,
    PipeEnergy.dipole_pairing μ L b R hb.1 (hb.2.trans_le ha)]
  ring

theorem spectral_limit (cell pipe : ℝ → ℕ → ℝ)
    (hc : ∀ b ∈ Ioo 0 a, HasSum (cell b) (2 * ⟪p.J b,p.cell b⟫))
    (hp : ∀ b ∈ Ioo 0 a, HasSum (pipe b) (2 * ⟪p.j b,p.small b⟫))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    Tendsto (fun b => (∑' n, (cell b n - pipe b n)) / 2) (𝓝[>] 0) (𝓝 (p.excess r)) := by
  apply (p.limit hr).congr'
  have hl : ∀ᶠ b in 𝓝[>] (0:ℝ), b < a :=
    (eventually_lt_nhds p.a_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hl] with b hb hba
  have hin : b ∈ Ioo 0 a := ⟨hb,hba⟩
  rw [((hc b hin).sub (hp b hin)).tsum_eq, excess]
  ring

end Family
end
end Cavity.HOM
