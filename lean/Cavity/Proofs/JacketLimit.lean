-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.JacketSolve
public import Cavity.Proofs.Radial

@[expose] public section

/-! Match the axial amplitude one in the vacuum bore. The magnetic
component h contains the impedance factor and the factor i. The electric
components in the shell have magnitudes |f| and |h/β|. -/
namespace Cavity.Jacket
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

theorem bound_magnitude {a β M w : ℝ} (hb : 0 < β) (hm : 0 ≤ M)
    {f h : ℝ → ℝ → ℝ}
    (control : ∀ᶠ δ : ℝ in 𝓝[>] 0, Continuous (f δ) ∧ Continuous (h δ) ∧
      ∀ t ∈ Icc (0:ℝ) 1, |f δ t| ≤ M ∧ |h δ t| ≤ M) :
    BoundedJacket w a (M+M/β) (magnitude a β f h) := by
  filter_upwards [self_mem_nhdsWithin,control] with δ hd hc
  have hd' : 0 < δ := hd
  obtain ⟨hf,hh,hc'⟩ := hc
  constructor
  · apply Continuous.intervalIntegrable
    unfold magnitude
    fun_prop
  intro r hr
  let t := (r-a)/δ
  have ht : t ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hr.1) hd'.le,
      (div_le_iff₀ hd').mpr (by linarith [hr.2])⟩
  obtain ⟨h₁,h₂⟩ := hc' t ht
  have hh' : |h δ t / β| ≤ M / β := by
    rw [abs_div,abs_of_pos hb]
    exact div_le_div_of_nonneg_right h₂ hb.le
  rw [magnitude,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change f δ t ^ 2 + (h δ t / β) ^ 2 ≤ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have ht' := pow_le_pow_left₀ (abs_nonneg _) hh' 2
  rw [sq_abs] at hs ht'
  nlinarith [div_nonneg hm hb.le]

theorem matching {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) :
    0 < Radial.u ((k/β)^2-k^2) a ∧ 0 < k * Radial.v ((k/β)^2-k^2) a := by
  have h : k ≤ k/β := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hk.le hle)
  have hd : 0 ≤ (k/β)^2 - k^2 := by nlinarith
  have ht : 0 ≤ Radial.t ((k/β)^2-k^2) a := by unfold Radial.t; positivity
  have hp (m : ℕ) : 0 < Series.family m (Radial.t ((k/β)^2-k^2) a) := by
    rw [Series.split]
    apply add_pos_of_pos_of_nonneg (by positivity)
    exact tsum_nonneg fun n => by unfold Series.term; positivity
  exact ⟨hp 0, mul_pos hk (mul_pos (half_pos ha) (hp 1))⟩

theorem synchronous_root {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    lambda0 (Radial.u 0 a) k (k * Radial.v 0 a) = 2/(k^2*a) := by
  norm_num [Radial.u,Radial.v,Radial.t,Series.initial,lambda0]
  field_simp

theorem jacket_root {k a κ : ℝ} (hκ : 0 < κ) :
    lambda0 (Radial.u (κ^2) a) k (k * Radial.v (κ^2) a) =
      κ * Series.first 1 (κ*a) / (k^2 * Series.second 1 (κ*a)) := by
  have hv : Series.second 1 (κ*a) = κ * Radial.v (κ^2) a := by
    simp only [Series.second,Radial.v,Radial.t,one_mul,mul_pow]
    ring
  have hu : Series.first 1 (κ*a) = Radial.u (κ^2) a := by
    simp only [Series.first,Radial.u,Radial.t,one_mul,mul_pow]
  rw [hv,hu,lambda0,show k^2 * (κ * Radial.v (κ^2) a) =
    κ * (k * (k * Radial.v (κ^2) a)) by ring]
  exact (mul_div_mul_left _ _ hκ.ne').symm

/-- The radial model attains the claimed ceiling in the limit. The
normalization counts two equal, orthogonal harmonics for the standing
case. Realizing those fields on a periodic three-dimensional cell is
separate from solving the matching and wall equations. -/
theorem sharp {a k β ε η c L : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (hle : β ≤ 1) (he : 0 < ε) (hc : 0 < c) (hl : 0 < L)
    (vac : ε*c*η = 1) (standing : Bool) :
    let d := (k/β)^2-k^2
    let A := Radial.u d a
    let H := k * Radial.v d a
    let x := lambda0 A k H
    let Φ := Series.eFactor (k*a) (argument (k*a) β)
    let σ := wave standing
    ∃ (F G : ℝ → ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (D : ℝ),
      let f := fun δ => F (lam δ) δ
      let h := fun δ => G (lam δ) δ
      Tuning (fun y δ => F y δ 1) (x/2) (2*x) x D lam ∧
      (∀ᶠ δ : ℝ in 𝓝[>] 0,
        f δ 0 = A ∧ h δ 0 = H ∧ f δ 1 = 0 ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f δ) (-k*(lam δ-δ/β^2)*h δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h δ) (δ*(k*f δ t-h δ t/(a+δ*t))) t)) ∧
      Tendsto (shellEnergy ε L a β σ f h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ => rq L (c*k) (boreEnergy ε L a Φ σ) (shellEnergy ε L a β σ f h δ))
        (𝓝[>] 0) (𝓝 (rqCeiling σ η k L a Φ)) := by
  intro d A H x Φ σ
  obtain ⟨hA,hH⟩ := matching ha hk hb hle
  have hx : 0 < x := lambda0_pos hA hk hH
  have hs : 0 < σ := wave_pos standing
  have hΦ : 0 < Φ := by
    unfold Φ
    rw [Series.eq_e]
    exact (Series.modified.phi_pos (mul_pos hk ha) (by unfold argument; positivity : 0 ≤
      argument (k*a) β)).1
  have hB : 0 < boreEnergy ε L a Φ σ := by unfold boreEnergy; positivity
  have hw : 0 ≤ ε * π * L / σ := by positivity
  obtain ⟨F,G,M,D,lam,ht,hm,sol⟩ := exact_family ha hk hb hA hH
    (half_lt_self hx) (show x < 2*x by linarith)
  let f := fun δ => F (lam δ) δ
  let h := fun δ => G (lam δ) δ
  have hj : BoundedJacket (ε * π * L / σ) a (M+M/β) (magnitude a β f h) := by
    apply bound_magnitude hb hm
    filter_upwards [sol] with δ hδ
    obtain ⟨_,_,_,h₁,h₂,_,_,h₃⟩ := hδ
    exact ⟨h₁,h₂,h₃⟩
  have hnorm : σ * (2 * boreEnergy ε L a Φ σ) = ε * π * a ^ 2 * L * (1:ℝ)^2 * Φ := by
    unfold boreEnergy
    field_simp
  have hr := (saturation hc hk ha hl one_pos hΦ hB hw hj vac hnorm).2.1
  refine ⟨F,G,lam,D,ht,?_,(exterior_energy ha hw hj).2.2,?_⟩
  · filter_upwards [sol] with δ hδ
    obtain ⟨h₁,h₂,h₃,_,_,h₄,h₅,_⟩ := hδ
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · simpa only [mul_one,shellEnergy] using hr

end
end Cavity.Jacket
