-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Bessel

open Set Filter
open scoped Topology

namespace Pair

variable (p : Pair)

private noncomputable def F (x : ℝ) : ℝ := x ^ 2 / 2 * p.A x

private noncomputable def C (x : ℝ) : ℝ := x * p.I₀ x * p.I₁ x

private noncomputable def G (x : ℝ) : ℝ := p.C x - p.F x

private theorem withSlope {f : ℝ → ℝ} {x a b : ℝ}
    (h : HasDerivAt f a x) (e : a = b) : HasDerivAt f b x := by
  rw [← e]
  exact h

private theorem weighted (x : ℝ) :
    ∃ v : ℝ, HasDerivAt p.I₁ v x ∧ x * v = x * p.I₀ x - p.I₁ x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1 / 2, p.d₁_zero, by simp [p.zero₁]⟩
  refine ⟨_, p.d₁ x hx, ?_⟩
  field_simp [hx]

theorem continuous₀ : Continuous p.I₀ :=
  continuous_iff_continuousAt.mpr fun x => (p.d₀ x).continuousAt

theorem continuous₁ : Continuous p.I₁ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨_, hv, _⟩ := p.weighted x
  exact hv.continuousAt

private theorem dA (x : ℝ) :
    ∃ d : ℝ, HasDerivAt p.A d x ∧ x * d = 2 * p.I₁ x ^ 2 := by
  obtain ⟨v, hv, he⟩ := p.weighted x
  refine ⟨_, ((p.d₀ x).pow 2).sub (hv.pow 2), ?_⟩
  linear_combination (-2 * p.I₁ x) * he

private theorem dF (x : ℝ) : HasDerivAt p.F (x * p.I₀ x ^ 2) x := by
  obtain ⟨d, hd, he⟩ := p.dA x
  refine withSlope ((((hasDerivAt_id' x).pow 2).div_const 2).mul hd) ?_
  unfold A
  simp only [Pi.pow_apply]
  linear_combination (x / 2) * he

private theorem dC (x : ℝ) :
    HasDerivAt p.C (x * (p.I₀ x ^ 2 + p.I₁ x ^ 2)) x := by
  obtain ⟨v, hv, he⟩ := p.weighted x
  refine withSlope (((hasDerivAt_id' x).mul (p.d₀ x)).mul hv) ?_
  simp only [Pi.mul_apply]
  linear_combination p.I₀ x * he

private theorem dG (x : ℝ) : HasDerivAt p.G (x * p.I₁ x ^ 2) x := by
  refine withSlope ((p.dC x).sub (p.dF x)) ?_
  ring

private theorem radial {f P : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t : ℝ, HasDerivAt P (t * f t ^ 2) t) (h0 : P 0 = 0) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t * f t ^ 2) = P x := by
  have hc : Continuous (fun t : ℝ => t * f t ^ 2) :=
    continuous_id.mul (hf.pow 2)
  calc
    _ = P x - P 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 x)
    _ = P x := by rw [h0, sub_zero]

private theorem scale_G {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * p.G x = p.B x := by
  unfold G C F A B
  field_simp [hx.ne']
  ring

theorem lommel₀ {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * (∫ t in (0 : ℝ)..x, t * p.I₀ t ^ 2) =
      p.I₀ x ^ 2 - p.I₁ x ^ 2 := by
  rw [radial p.continuous₀ p.dF (by simp [F]) x]
  unfold F A
  field_simp [hx.ne']

theorem lommel₁ {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * (∫ t in (0 : ℝ)..x, t * p.I₁ t ^ 2) =
      p.I₁ x ^ 2 - p.I₀ x ^ 2 + 2 / x * p.I₀ x * p.I₁ x := by
  rw [radial p.continuous₁ p.dG (by simp [G, C, F]) x]
  exact p.scale_G hx

theorem one_le_A {x : ℝ} (hx : 0 ≤ x) : 1 ≤ p.A x := by
  have hc : Continuous p.A := (p.continuous₀.pow 2).sub (p.continuous₁.pow 2)
  have hm : MonotoneOn p.A (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
    · intro t _
      obtain ⟨_, hd, _⟩ := p.dA t
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      change 0 < t at ht
      obtain ⟨d, hd, he⟩ := p.dA t
      rw [hd.deriv]
      by_contra! hn
      have hneg := mul_neg_of_pos_of_neg ht hn
      nlinarith [sq_nonneg (p.I₁ t)]
  have h := hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx) hx
  simpa [A, p.zero₀, p.zero₁] using h

private theorem pos_of_deriv {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    (hp : ∀ t, 0 < t → 0 < g t) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact hp t ht
  simpa only [h0] using
    hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx.le) hx

private theorem C_pos {x : ℝ} (hx : 0 < x) : 0 < p.C x := by
  refine pos_of_deriv p.dC (by simp [C]) ?_ hx
  intro t ht
  have ha := p.one_le_A ht.le
  unfold A at ha
  exact mul_pos ht (by nlinarith [sq_nonneg (p.I₁ t)])

theorem B_pos {x : ℝ} (hx : 0 < x) : 0 < p.B x := by
  have hg : 0 < p.G x := by
    refine pos_of_deriv p.dG (by simp [G, C, F]) ?_ hx
    intro t ht
    have hn : p.I₁ t ≠ 0 := by
      intro h
      have h' := p.C_pos ht
      simp [C, h] at h'
    exact mul_pos ht (sq_pos_of_ne_zero hn)
  rw [← p.scale_G hx]
  exact mul_pos (by positivity) hg

@[simp] theorem phiE_zero (ka : ℝ) : p.phiE ka 0 = 1 + ka ^ 2 / 8 := by
  simp [phiE]

@[simp] theorem phiH_zero (ka : ℝ) : p.phiH ka 0 = ka ^ 2 / 8 := by
  simp [phiH]

theorem phi_of_kinematics {ka x β γ : ℝ} (hx : 0 < x)
    (hγ : γ ^ 2 - β ^ 2 * γ ^ 2 = 1) (hk : β ^ 2 * γ ^ 2 = (ka / x) ^ 2) :
    p.phiE ka x = p.A x + γ ^ 2 * p.B x ∧
    p.phiH ka x = β ^ 2 * γ ^ 2 * p.B x := by
  have he : 1 + (ka / x) ^ 2 = γ ^ 2 := by linarith
  constructor
  · rw [phiE, ite_eq_right hx.ne', he]
  · rw [phiH, ite_eq_right hx.ne', hk]

theorem phi_sub_of_pos (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    p.phiE ka x - p.phiH ka x = 2 / x * p.I₀ x * p.I₁ x := by
  simp only [phiE, phiH, ite_eq_right hx.ne', A, B]
  ring

theorem phi_sub_zero (ka : ℝ) : p.phiE ka 0 - p.phiH ka 0 = 1 := by
  rw [p.phiE_zero, p.phiH_zero]
  ring

theorem phi_sub_pos (ka : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.phiE ka x - p.phiH ka x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [p.phi_sub_zero]
    norm_num
  rw [p.phi_sub_of_pos ka h]
  have he : 2 / x * p.I₀ x * p.I₁ x = 2 / x ^ 2 * p.C x := by
    unfold C
    field_simp [h.ne']
  rw [he]
  exact mul_pos (by positivity) (p.C_pos h)

theorem phi_pos {ka x : ℝ} (hk : 0 < ka) (hx : 0 ≤ x) :
    0 < p.phiE ka x ∧ 0 < p.phiH ka x := by
  have hh : 0 < p.phiH ka x := by
    rcases hx.eq_or_lt with h | h
    · subst x
      rw [p.phiH_zero]
      positivity
    rw [phiH, ite_eq_right h.ne']
    exact mul_pos (by positivity) (p.B_pos h)
  exact ⟨hh.trans (sub_pos.mp (p.phi_sub_pos ka hx)), hh⟩

theorem continuousAt_phiH (s : Taylor p) (ka : ℝ) :
    ContinuousAt (p.phiH ka) 0 := by
  let r : ℝ → ℝ := fun x => ka ^ 2 *
    ((1 / 2 + x ^ 2 * s.v x) ^ 2 + p.I₀ x * (2 * s.v x - s.u x))
  have hr : ContinuousAt r 0 := by
    have hu := s.cu
    have hv := s.cv
    have hi := p.continuous₀
    unfold r
    fun_prop
  refine hr.congr ?_
  filter_upwards [s.series₀, s.series₁] with x h₀ h₁
  by_cases hx : x = 0
  · subst x
    simp only [r, p.phiH_zero, p.zero₀, s.u0, s.v0]
    ring
  simp only [r, phiH, ite_eq_right hx, B, h₀, h₁]
  field_simp [hx]
  ring

theorem continuousAt_phiE (s : Taylor p) (ka : ℝ) :
    ContinuousAt (p.phiE ka) 0 := by
  let r : ℝ → ℝ := fun x =>
    2 * p.I₀ x * (1 / 2 + x ^ 2 * s.v x) + p.phiH ka x
  have hr : ContinuousAt r 0 := by
    have hv := s.cv
    have hi := p.continuous₀
    have hh := p.continuousAt_phiH s ka
    unfold r
    fun_prop
  refine hr.congr ?_
  filter_upwards [s.series₁] with x h₁
  by_cases hx : x = 0
  · subst x
    simp only [r, p.phiE_zero, p.phiH_zero, p.zero₀]
    ring
  simp only [r, phiE, phiH, ite_eq_right hx, A, B, h₁]
  field_simp [hx]
  ring

/-- Both physical right-hand limits at fixed `ka`, including the
capacitive difference. The formulas also hold algebraically for `ka = 0`. -/
theorem phi_limits (s : Taylor p) (ka : ℝ) :
    Tendsto (p.phiE ka) (𝓝[>] 0) (𝓝 (1 + ka ^ 2 / 8)) ∧
    Tendsto (p.phiH ka) (𝓝[>] 0) (𝓝 (ka ^ 2 / 8)) ∧
    Tendsto (fun x => p.phiE ka x - p.phiH ka x) (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (p.phiE ka) (𝓝[>] 0) (𝓝 (p.phiE ka 0)) :=
    (p.continuousAt_phiE s ka).continuousWithinAt
  have hh : Tendsto (p.phiH ka) (𝓝[>] 0) (𝓝 (p.phiH ka 0)) :=
    (p.continuousAt_phiH s ka).continuousWithinAt
  have hd := he.sub hh
  rw [p.phi_sub_zero] at hd
  rw [p.phiE_zero] at he
  rw [p.phiH_zero] at hh
  exact ⟨he, hh, hd⟩

end Pair

end Cavity.Bessel
