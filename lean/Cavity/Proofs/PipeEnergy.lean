-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.PipeEnergy

noncomputable section

open Real Filter
open scoped Topology

theorem monoIn_hasDerivAt (μ b ρ r : ℝ) (hb : 0 < b) :
    HasDerivAt (monoIn μ b ρ) (monoInD μ b r) r := by
  have h := (((hasDerivAt_id' r).pow 2).div_const (2 * b ^ 2)).const_sub
    (Real.log (ρ / b) + 1 / 2)
  unfold monoIn monoInD
  convert h.const_mul (μ / (2 * π)) using 1
  norm_num
  field_simp [hb.ne', Real.pi_ne_zero]

theorem monoOut_hasDerivAt (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    HasDerivAt (monoOut μ ρ) (monoOutD μ r) r := by
  have h := ((hasDerivAt_const r ρ).div (hasDerivAt_id' r) hr.ne').log
    (div_ne_zero hρ.ne' hr.ne')
  unfold monoOut monoOutD
  convert h.const_mul (μ / (2 * π)) using 1
  norm_num [Pi.div_apply]
  field_simp
  exact Or.inl trivial

theorem dipIn_hasDerivAt (μ b ρ r : ℝ) (hb : 0 < b) (hρ : 0 < ρ) :
    HasDerivAt (dipIn μ b ρ) (dipInD μ b ρ r) r := by
  have hx := hasDerivAt_id' r
  have h := ((hx.pow 2).div_const (b ^ 4)).const_sub (2 / b ^ 2 - 1 / ρ ^ 2)
  unfold dipIn dipInD
  convert (hx.const_mul (μ / (2 * π))).mul h using 1
  norm_num
  field_simp [hb.ne', hρ.ne', Real.pi_ne_zero]
  ring

theorem dipOut_hasDerivAt (μ ρ r : ℝ) (_hρ : 0 < ρ) (hr : 0 < r) :
    HasDerivAt (dipOut μ ρ) (dipOutD μ ρ r) r := by
  have hx := hasDerivAt_id' r
  have h := ((hasDerivAt_const r (1 : ℝ)).div hx hr.ne').sub
    (hx.div_const (ρ ^ 2))
  unfold dipOut dipOutD
  convert h.const_mul (μ / (2 * π)) using 1
  norm_num

theorem monopole_matching (μ b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    monoIn μ b ρ b = monoOut μ ρ b ∧
    deriv (monoIn μ b ρ) b = deriv (monoOut μ ρ) b := by
  constructor
  · unfold monoIn monoOut
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  · rw [(monoIn_hasDerivAt μ b ρ b hb).deriv,
        (monoOut_hasDerivAt μ ρ b (hb.trans hbρ) hb).deriv]
    unfold monoInD monoOutD
    field_simp [hb.ne', Real.pi_ne_zero]

theorem dipole_matching (μ b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    dipIn μ b ρ b = dipOut μ ρ b ∧
    deriv (dipIn μ b ρ) b = deriv (dipOut μ ρ) b := by
  have hρ := hb.trans hbρ
  constructor
  · unfold dipIn dipOut
    field_simp [hb.ne', hρ.ne', Real.pi_ne_zero]
    ring
  · rw [(dipIn_hasDerivAt μ b ρ b hb hρ).deriv,
        (dipOut_hasDerivAt μ ρ b hρ hb).deriv]
    unfold dipInD dipOutD
    field_simp [hb.ne', hρ.ne', Real.pi_ne_zero]
    ring

theorem exterior_values (μ b ρ r : ℝ) (hb : 0 < b) (hbρ : b < ρ) (hr : b ≤ r) :
    monopole μ b ρ r = monoOut μ ρ r ∧ dipole μ b ρ r = dipOut μ ρ r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp only [monopole, dipole, ite_eq_left le_rfl]
    exact ⟨(monopole_matching μ b ρ hb hbρ).1, (dipole_matching μ b ρ hb hbρ).1⟩
  · simp [monopole, dipole, not_le.mpr h]

theorem exterior_agreement (μ b₁ b₂ ρ r θ : ℝ)
    (hb₁ : 0 < b₁) (h₁₂ : b₁ < b₂) (hb₂ρ : b₂ < ρ) (hr : b₂ ≤ r) :
    monopole μ b₁ ρ r = monopole μ b₂ ρ r ∧
    dipole μ b₁ ρ r = dipole μ b₂ ρ r ∧
    dipoleZ μ b₁ ρ r θ = dipoleZ μ b₂ ρ r θ := by
  have h₁ := exterior_values μ b₁ ρ r hb₁ (h₁₂.trans hb₂ρ) (h₁₂.le.trans hr)
  have h₂ := exterior_values μ b₂ ρ r (hb₁.trans h₁₂) hb₂ρ hr
  simp only [dipoleZ, h₁.1, h₁.2, h₂.1, h₂.2, and_self]

theorem wall_zero (μ b ρ θ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    monopole μ b ρ ρ = 0 ∧ dipole μ b ρ ρ = 0 ∧ dipoleZ μ b ρ ρ θ = 0 := by
  have hρ := hb.trans hbρ
  have h := exterior_values μ b ρ ρ hb hbρ hbρ.le
  have hd : dipOut μ ρ ρ = 0 := by
    unfold dipOut
    field_simp [hρ.ne', Real.pi_ne_zero]
    ring
  simp [dipoleZ, h.1, h.2, hd, monoOut, hρ.ne']

private theorem negRadial_eq (m : ℕ) {f g : ℝ → ℝ} {r d : ℝ} (hr : 0 < r)
    (hd : HasDerivAt g d r) (h : ∀ x, 0 < x → HasDerivAt f (g x) x) :
    negRadial m f r = -(d + g r / r - (m : ℝ) ^ 2 * f r / r ^ 2) := by
  have he : deriv f =ᶠ[𝓝 r] g := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    exact (h x hx).deriv
  unfold negRadial
  rw [he.deriv_eq, hd.deriv, (h r hr).deriv]

-- Each equation concerns a smooth branch. The source jumps at the interface.
theorem monoIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hr : 0 < r) :
    negRadial 0 (monoIn μ b ρ) r = μ / (π * b ^ 2) := by
  have hd : HasDerivAt (monoInD μ b) (μ / (2 * π) * (-1 / b ^ 2)) r := by
    unfold monoInD
    exact (((hasDerivAt_id' r).neg).div_const (b ^ 2)).const_mul _
  rw [negRadial_eq 0 hr hd (fun x _ => monoIn_hasDerivAt μ b ρ x hb)]
  norm_num [monoInD]
  field_simp [hb.ne', hr.ne', Real.pi_ne_zero]
  ring

theorem monoOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 0 (monoOut μ ρ) r = 0 := by
  have hd : HasDerivAt (monoOutD μ) (μ / (2 * π) * (1 / r ^ 2)) r := by
    have h := (hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_id' r) hr.ne'
    unfold monoOutD
    convert h.const_mul (μ / (2 * π)) using 1
    norm_num
  rw [negRadial_eq 0 hr hd (fun x hx => monoOut_hasDerivAt μ ρ x hρ hx)]
  norm_num [monoOutD]
  field_simp [hr.ne', Real.pi_ne_zero]
  ring

theorem dipIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipIn μ b ρ) r = μ * (4 * r / (π * b ^ 4)) := by
  have hd : HasDerivAt (dipInD μ b ρ) (μ / (2 * π) * (-6 * r / b ^ 4)) r := by
    have h := ((((hasDerivAt_id' r).pow 2).const_mul 3).div_const (b ^ 4)).const_sub
      (2 / b ^ 2 - 1 / ρ ^ 2)
    unfold dipInD
    convert h.const_mul (μ / (2 * π)) using 1
    norm_num
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  rw [negRadial_eq 1 hr hd (fun x _ => dipIn_hasDerivAt μ b ρ x hb hρ)]
  norm_num [dipInD, dipIn]
  field_simp [hb.ne', hρ.ne', hr.ne', Real.pi_ne_zero]
  ring

theorem dipOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipOut μ ρ) r = 0 := by
  have hd : HasDerivAt (dipOutD μ ρ) (μ / (2 * π) * (2 / r ^ 3)) r := by
    have h := ((hasDerivAt_const r (-1 : ℝ)).div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr.ne')).sub_const (1 / ρ ^ 2)
    unfold dipOutD
    convert h.const_mul (μ / (2 * π)) using 1
    norm_num [Pi.div_apply, Pi.pow_apply]
    field_simp
    exact Or.inl trivial
  rw [negRadial_eq 1 hr hd (fun x hx => dipOut_hasDerivAt μ ρ x hρ hx)]
  norm_num [dipOutD, dipOut]
  field_simp [hρ.ne', hr.ne', Real.pi_ne_zero]
  ring

open intervalIntegral in
private theorem integral_two_powers (f : ℝ → ℝ) (A B : ℝ) (m n : ℕ)
    {b : ℝ} (hb : 0 < b) (hf : ∀ x, x ≤ b → f x = A * x ^ m - B * x ^ n) :
    (∫ x in (0 : ℝ)..b, f x) =
      A * (b ^ (m + 1) / ((m : ℝ) + 1)) - B * (b ^ (n + 1) / ((n : ℝ) + 1)) := by
  have hm : Continuous (fun x : ℝ => A * x ^ m) := by fun_prop
  have hn : Continuous (fun x : ℝ => B * x ^ n) := by fun_prop
  calc
    _ = ∫ x in (0 : ℝ)..b, A * x ^ m - B * x ^ n := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hb.le] at hx
      exact hf x hx.2
    _ = _ := by
      rw [intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_pow, integral_pow]
      simp

/-- The unit-current monopole pairing after angular and longitudinal integration. -/
theorem monopole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (_hbρ : b < ρ) :
    (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * monopole μ b ρ r) =
      μ * L / (2 * π) * (Real.log (ρ / b) + 1 / 4) := by
  have h := integral_two_powers (fun r => r * monopole μ b ρ r)
    (μ / (2 * π) * (Real.log (ρ / b) + 1 / 2)) (μ / (2 * π) / (2 * b ^ 2))
    1 3 hb (by
      intro r hr
      simp only [monopole, ite_eq_left hr, monoIn]
      ring)
  rw [h]
  norm_num
  field_simp [hb.ne', Real.pi_ne_zero]
  ring

/-- The unit-moment dipole pairing, with the angular cos² integral absorbed. -/
theorem dipole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * dipole μ b ρ r) =
      μ * L / (2 * π) * (4 / (3 * b ^ 2) - 1 / ρ ^ 2) := by
  have hρ := hb.trans hbρ
  have h := integral_two_powers (fun r => r ^ 2 * dipole μ b ρ r)
    (μ / (2 * π) * (2 / b ^ 2 - 1 / ρ ^ 2)) (μ / (2 * π) / b ^ 4)
    3 5 hb (by
      intro r hr
      simp only [dipole, ite_eq_left hr, dipIn]
      ring)
  rw [h]
  norm_num
  field_simp [hb.ne', hρ.ne', Real.pi_ne_zero]
  ring

end

end Cavity.PipeEnergy
