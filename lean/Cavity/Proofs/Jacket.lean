-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Jacket

open Filter Set MeasureTheory Asymptotics
open scoped Topology

theorem lambda0_pos {f k h : ℝ} (hf : 0 < f) (hk : 0 < k) (hh : 0 < h) :
    0 < lambda0 f k h :=
  div_pos hf (mul_pos hk hh)

theorem affine_root_iff {f k h x : ℝ} (hk : 0 < k) (hh : 0 < h) :
    f - k * x * h = 0 ↔ x = lambda0 f k h := by
  rw [lambda0, eq_div_iff (mul_pos hk hh).ne']
  constructor <;> intro he <;> linarith only [he]

theorem lambda0_root {f k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    f - k * lambda0 f k h * h = 0 :=
  (affine_root_iff hk hh).2 rfl

private theorem thickness_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ :=
  self_mem_nhdsWithin

private theorem small_mul (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, c * δ < b := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => c * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul c
  exact (tendsto_order.mp ht).2 b hb

private theorem linear_bound {g : ℝ → ℝ} {b D : ℝ}
    (hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, |g δ - b| ≤ D * δ) :
    (fun δ => g δ - b) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ) ∧
      Tendsto g (𝓝[>] 0) (𝓝 b) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound D ?_
    filter_upwards [thickness_pos, hb] with δ hδ he
    simpa only [Real.norm_eq_abs, abs_of_pos hδ] using he
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb, small_mul D hε] with δ he ht
    rw [Real.dist_eq]
    exact lt_of_le_of_lt he ht

/-- The analytic input is continuity in the tuning parameter and a uniform
first-order perturbation estimate on one fixed interval around the limiting
root. These hypotheses can be supplied by parameter dependence of the ODE. -/
theorem exists_tuning {F : ℝ → ℝ → ℝ} {f k h C l u : ℝ}
    (hf : 0 < f) (hk : 0 < k) (hh : 0 < h)
    (hl : l < lambda0 f k h) (hu : lambda0 f k h < u)
    (hzero : ∀ x ∈ Icc l u, F x 0 = f - k * x * h)
    (hF : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ContinuousOn (fun x => F x δ) (Icc l u) ∧
      ∀ x ∈ Icc l u, |F x δ - (f - k * x * h)| ≤ C * δ) :
    ∃ lam : ℝ → ℝ, Tuning F l u (lambda0 f k h) (C / (k * h)) lam := by
  classical
  have h₀ := lambda0_pos hf hk hh
  have hz := lambda0_root (f := f) hk hh
  have hkh := mul_pos hk hh
  have hlu : l ≤ u := (hl.trans hu).le
  have hm : lambda0 f k h ∈ Icc l u := ⟨hl.le, hu.le⟩
  have hleft : 0 < f - k * l * h := by
    have hp := mul_pos (sub_pos.mpr hl) hkh
    linarith only [hz, hp]
  have hright : 0 < -(f - k * u * h) := by
    have hp := mul_pos (sub_pos.mpr hu) hkh
    linarith only [hz, hp]
  let P (δ x : ℝ) : Prop := x ∈ Icc l u ∧ F x δ = 0
  have hex : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ x, P δ x := by
    filter_upwards [hF, small_mul C hleft, small_mul C hright] with δ hd ha hb
    have hfl : 0 ≤ F l δ := by
      have he := (abs_le.mp (hd.2 l ⟨le_rfl, hlu⟩)).1
      linarith only [ha, he]
    have hfu : F u δ ≤ 0 := by
      have he := (abs_le.mp (hd.2 u ⟨hlu, le_rfl⟩)).2
      linarith only [hb, he]
    exact intermediate_value_Icc' hlu hd.1
      (show (0 : ℝ) ∈ Icc (F u δ) (F l δ) from ⟨hfu, hfl⟩)
  have select (δ : ℝ) : ∃ x, (∃ y, P δ y) → P δ x := by
    by_cases he : ∃ y, P δ y
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨0, fun hy => (he hy).elim⟩
  choose lam hlam using select
  have hinit : P 0 (lam 0) :=
    hlam 0 ⟨lambda0 f k h, hm, (hzero _ hm).trans hz⟩
  have hl0 : lam 0 = lambda0 f k h :=
    (affine_root_iff hk hh).1 ((hzero _ hinit.1).symm.trans hinit.2)
  have hroot : ∀ᶠ δ : ℝ in 𝓝[>] 0, P δ (lam δ) :=
    hex.mono fun δ he => hlam δ he
  have hest : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |lam δ - lambda0 f k h| ≤ C / (k * h) * δ := by
    filter_upwards [hroot, hF] with δ hr hd
    have he := hd.2 (lam δ) hr.1
    have hid : 0 - (f - k * lam δ * h) =
        (lam δ - lambda0 f k h) * (k * h) := by
      linarith only [hz]
    rw [hr.2, hid, abs_mul, abs_of_pos hkh] at he
    rw [div_mul_eq_mul_div, le_div_iff₀ hkh]
    exact he
  obtain ⟨ho, ht⟩ := linear_bound hest
  refine ⟨lam, hl0, hinit.2, hroot, ?_, hest, ho, ht, ?_⟩
  · filter_upwards [thickness_pos, (tendsto_order.mp ht).1 0 h₀] with δ hd hp
    exact ⟨hp, div_pos hp hd, div_mul_cancel₀ _ hd.ne'⟩
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [thickness_pos, small_mul b (half_pos h₀),
      (tendsto_order.mp ht).1 _ (half_lt_self h₀)] with δ hd hb hp
    exact (le_div_iff₀ hd).2 (hb.trans hp).le

variable {V : Type*} [NormedAddCommGroup V]

theorem exterior_energy {w a M : ℝ} {E : ℝ → ℝ → V}
    (ha : 0 < a) (hw : 0 ≤ w) (hE : BoundedJacket w a M E) :
    (∀ᶠ δ : ℝ in 𝓝[>] 0, 0 ≤ exteriorEnergy w a E δ ∧
      exteriorEnergy w a E δ ≤ w * (a + 1) * M ^ 2 * δ) ∧
    exteriorEnergy w a E =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ) ∧
    Tendsto (exteriorEnergy w a E) (𝓝[>] 0) (𝓝 0) := by
  let K := w * (a + 1) * M ^ 2
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := by
    simpa only [one_mul] using small_mul 1 (show (0 : ℝ) < 1 by norm_num)
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 ≤ exteriorEnergy w a E δ ∧ exteriorEnergy w a E δ ≤ K * δ := by
    filter_upwards [thickness_pos, hsmall, hE] with δ hd hs he
    have hab : a ≤ a + δ := by linarith
    constructor
    · unfold exteriorEnergy
      apply intervalIntegral.integral_nonneg hab
      intro r hr
      exact mul_nonneg (mul_nonneg hw (ha.le.trans hr.1)) (sq_nonneg _)
    · unfold exteriorEnergy
      calc
        _ ≤ ∫ _r in a..a + δ, K := by
          apply intervalIntegral.integral_mono_on hab he.1 intervalIntegrable_const
          intro r hr
          have hr1 : r ≤ a + 1 := by linarith [hr.2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr1 hw)
            (pow_le_pow_left₀ (norm_nonneg _) (he.2 r hr) 2)
            (sq_nonneg _) (mul_nonneg hw (by positivity))
        _ = K * δ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          ring
  refine ⟨hb, ?_⟩
  have herr : ∀ᶠ δ : ℝ in 𝓝[>] 0, |exteriorEnergy w a E δ - 0| ≤ K * δ := by
    filter_upwards [hb] with δ hd
    rw [sub_zero, abs_of_nonneg hd.1]
    exact hd.2
  simpa only [sub_zero] using linear_bound (g := exteriorEnergy w a E) herr

/-- The bore normalization covers both wave factors through σ. -/
theorem bore_ratio {σ ε η c k L a A Φ B : ℝ}
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hΦ : 0 < Φ) (hB : 0 < B)
    (hη : ε * c * η = 1)
    (hbore : σ * (2 * B) = ε * Real.pi * a ^ 2 * L * A ^ 2 * Φ) :
    rq (L * A) (c * k) B 0 = rqCeiling σ η k L a Φ := by
  have hπ := Real.pi_pos
  unfold rq rqCeiling
  rw [add_zero, div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = (ε * c * η) * ((L * A) ^ 2 * (Real.pi * (k * a) ^ 2 * Φ)) := by
      rw [hη, one_mul]
    _ = _ := by
      linear_combination -(c * η * k ^ 2 * L) * hbore

/-- With fixed matched bore amplitude, the actual energy includes the jacket
integral at every thickness. Its R/Q converges to the ceiling, and the
fraction of the ceiling attained converges to one. -/
theorem saturation {E : ℝ → ℝ → V} {w M σ ε η c k L a A Φ B : ℝ}
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hL : 0 < L) (hA : 0 < A)
    (hΦ : 0 < Φ) (hB : 0 < B) (hw : 0 ≤ w) (hE : BoundedJacket w a M E)
    (hη : ε * c * η = 1)
    (hbore : σ * (2 * B) = ε * Real.pi * a ^ 2 * L * A ^ 2 * Φ) :
    Tendsto (fun δ => 2 * (B + exteriorEnergy w a E δ)) (𝓝[>] 0) (𝓝 (2 * B)) ∧
    Tendsto (fun δ => rq (L * A) (c * k) B (exteriorEnergy w a E δ))
      (𝓝[>] 0) (𝓝 (rqCeiling σ η k L a Φ)) ∧
    Tendsto (fun δ => rq (L * A) (c * k) B (exteriorEnergy w a E δ) /
      rqCeiling σ η k L a Φ) (𝓝[>] 0) (𝓝 1) := by
  have hx := (exterior_energy ha hw hE).2.2
  have hu := (hx.const_add B).const_mul 2
  have hr : Tendsto (fun δ => rq (L * A) (c * k) B (exteriorEnergy w a E δ))
      (𝓝[>] 0) (𝓝 (rq (L * A) (c * k) B 0)) := by
    unfold rq
    exact tendsto_const_nhds.div (hu.const_mul (c * k)) (by positivity)
  have hn : rq (L * A) (c * k) B 0 ≠ 0 := by
    unfold rq
    positivity
  rw [← bore_ratio hc hk ha hΦ hB hη hbore]
  refine ⟨by simpa only [add_zero] using hu, hr, ?_⟩
  simpa only [div_self hn] using hr.div_const (rq (L * A) (c * k) B 0)

end Cavity.Jacket
