-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Bessel
public import Cavity.Proofs.Kinematics
public import Cavity.Proofs.Shapes
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! A single entire series for the modified and the ordinary Bessel pairs.
For index m its derivative is the series with index m+1. -/
namespace Cavity.Series
open Set Filter
open scoped Topology
noncomputable section

theorem bound (m n : ℕ) {t r : ℝ} (h : |t| ≤ r) :
    ‖term m n t‖ ≤ r ^ n / (n.factorial : ℝ) := by
  have ha : 1 ≤ ((n+m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+m)
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hm : 0 < ((n+m).factorial : ℝ) := by positivity
  rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hn hm), ← div_div]
  exact (div_le_self (by positivity) ha).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h n) hn.le)

theorem converges (m : ℕ) (t : ℝ) : Summable (fun n => term m n t) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded (fun n => bound m n le_rfl)

theorem initial (m : ℕ) : family m 0 = 1 / m.factorial := by
  unfold family
  rw [tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, zero_pow hn]

theorem term_deriv (m n : ℕ) (t : ℝ) :
    HasDerivAt (term m (n+1)) (term (m+1) n t) t := by
  unfold term
  convert ((hasDerivAt_id' t).pow (n+1)).div_const
    (((n+1).factorial : ℝ) * ((n+1+m).factorial : ℝ)) using 1
  rw [show n+1+m = n+(m+1) by omega, Nat.factorial_succ n]
  push_cast
  simp only [mul_one]
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem split (m : ℕ) (t : ℝ) :
    family m t = 1 / m.factorial + ∑' n, term m (n+1) t := by
  unfold family
  rw [(converges m t).tsum_eq_zero_add]
  simp [term]

theorem derivative (m : ℕ) (t : ℝ) :
    HasDerivAt (family m) (family (m+1) t) t := by
  let r := |t|+1
  have ht : t ∈ Ioo (-r) r := abs_lt.mp (by unfold r; linarith)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => term m (n+1)) (g' := term (m+1))
    (Real.summable_pow_div_factorial r) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_deriv m n y)
    (fun n y hy => bound (m+1) n (abs_lt.mpr hy).le)
    ht ((converges m t).comp_injective (Nat.succ_injective)) ht
  have ht' : family m = fun x => 1 / (m.factorial : ℝ) + ∑' n, term m (n+1) x :=
    funext (split m)
  rw [ht']
  exact hd.const_add _

theorem recurrence (t : ℝ) :
    family 0 t = family 1 t + t * family 2 t := by
  rw [split 0 t, split 1 t]
  have h : ∀ n, term 0 (n+1) t = term 1 (n+1) t + t * term 2 n t := by
    intro n
    simp only [term, Nat.add_zero, pow_succ]
    rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ (n+1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring
  simp_rw [h]
  have h1 : Summable (fun n => term 1 (n+1) t) :=
    (converges 1 t).comp_injective Nat.succ_injective
  rw [h1.tsum_add ((converges 2 t).mul_left t), tsum_mul_left]
  norm_num [family, add_assoc]

theorem arg_deriv (sign x : ℝ) :
    HasDerivAt (fun z : ℝ => sign*z^2/4) (sign*x/2) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul sign).div_const 4 using 1
  norm_num
  ring

theorem first_deriv (sign x : ℝ) :
    HasDerivAt (first sign) (sign * second sign x) x := by
  have hd := (derivative 0 (sign * x^2/4)).comp x (arg_deriv sign x)
  rw [show sign * second sign x = family 1 (sign*x^2/4) * (sign*x/2) by
    unfold second; ring]
  exact hd

theorem second_deriv (sign x : ℝ) :
    HasDerivAt (second sign) (first sign x - family 1 (sign*x^2/4) / 2) x := by
  have hd := (derivative 1 (sign * x^2/4)).comp x (arg_deriv sign x)
  rw [show first sign x - family 1 (sign*x^2/4)/2 =
      1/2 * family 1 (sign*x^2/4) + x/2 * (family 2 (sign*x^2/4) * (sign*x/2)) by
        unfold first; rw [recurrence]; ring]
  exact ((hasDerivAt_id' x).div_const 2).mul hd

theorem second_at_zero (sign : ℝ) : HasDerivAt (second sign) (1/2) 0 := by
  convert second_deriv sign 0 using 1
  norm_num [first, initial]

theorem second_off_zero (sign : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (second sign) (first sign x - second sign x / x) x := by
  convert second_deriv sign x using 1
  unfold second
  field_simp

def modified : Bessel.Pair where
  I₀ := first 1
  I₁ := second 1
  zero₀ := by norm_num [first, initial]
  zero₁ := by simp [second]
  d₀ := fun x => by simpa only [one_mul] using first_deriv 1 x
  d₁ := fun _ hx => second_off_zero 1 hx
  d₁_zero := second_at_zero 1

theorem ordinary : Shapes.BesselData (first (-1)) (second (-1)) := by
  constructor
  · norm_num [first, initial]
  · simp [second]
  · intro x
    simpa only [neg_one_mul] using first_deriv (-1) x
  · intro x
    split
    · subst x; exact second_at_zero _
    · exact second_off_zero _ (by assumption)

theorem continuous_slope (m : ℕ) :
    ContinuousAt (fun x : ℝ => dslope (family m) 0 (x^2/4)) 0 := by
  have hd : ContinuousAt (dslope (family m) 0) 0 :=
    continuousAt_dslope_same.mpr (derivative m 0).differentiableAt
  have h : ContinuousAt (fun x : ℝ => x^2/4) 0 := by fun_prop
  have h0 : ContinuousAt (dslope (family m) 0) ((fun x : ℝ => x^2/4) 0) := by
    norm_num only [zero_pow (by decide : 2 ≠ 0), zero_div]
    exact hd
  exact h0.comp (f := fun x : ℝ => x^2/4) h

def localExpansion : modified.Taylor where
  u x := dslope (family 0) 0 (x^2/4) / 4
  v x := dslope (family 1) 0 (x^2/4) / 8
  cu := (continuous_slope 0).div_const _
  cv := (continuous_slope 1).div_const _
  u0 := by norm_num [dslope_same, (derivative 0 0).deriv, initial]
  v0 := by norm_num [dslope_same, (derivative 1 0).deriv, initial, Nat.factorial]
  series₀ := by
    filter_upwards with x
    have h := sub_smul_dslope (family 0) 0 (x^2/4)
    norm_num [modified, first, initial, smul_eq_mul] at h ⊢
    linarith
  series₁ := by
    filter_upwards with x
    have h := sub_smul_dslope (family 1) 0 (x^2/4)
    norm_num [modified, second, initial, smul_eq_mul] at h ⊢
    linear_combination -(x/2) * h

theorem construction : ∃ p : Bessel.Pair, p.I₀ = first 1 ∧ p.I₁ = second 1 ∧
    Nonempty p.Taylor :=
  ⟨modified, rfl, rfl, ⟨localExpansion⟩⟩

theorem modified_lommel {x : ℝ} (hx : 0 < x) :
    2 / x^2 * (∫ t in (0:ℝ)..x, t * first 1 t ^ 2) =
      first 1 x ^ 2 - second 1 x ^ 2 ∧
    2 / x^2 * (∫ t in (0:ℝ)..x, t * second 1 t ^ 2) =
      second 1 x ^ 2 - first 1 x ^ 2 + 2 / x * first 1 x * second 1 x :=
  ⟨modified.lommel₀ hx, modified.lommel₁ hx⟩

theorem transverse_eq (x : ℝ) : transverse x = modified.B x := by
  change 2 / x * first 1 x * second 1 x - (first 1 x ^ 2 - second 1 x ^ 2) =
    second 1 x ^ 2 - first 1 x ^ 2 + 2 / x * first 1 x * second 1 x
  ring

theorem eq_e (ka : ℝ) : eFactor ka = modified.phiE ka := by
  funext x
  unfold eFactor Bessel.Pair.phiE
  rw [transverse_eq]
  rfl

theorem eq_h (ka : ℝ) : hFactor ka = modified.phiH ka := by
  funext x
  unfold hFactor Bessel.Pair.phiH
  rw [transverse_eq]

theorem capacitive (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    eFactor ka x - hFactor ka x = 2 / x * first 1 x * second 1 x ∧
    0 < eFactor ka x - hFactor ka x := by
  rw [eq_e, eq_h]
  exact ⟨modified.phi_sub_of_pos ka hx, modified.phi_sub_pos ka hx.le⟩

theorem light_line (ka : ℝ) :
    Tendsto (fun β => eFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (1 + ka^2/8)) ∧
    Tendsto (fun β => hFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (ka^2/8)) ∧
    Tendsto (fun β => eFactor ka (argument ka β) - hFactor ka (argument ka β))
      (𝓝[<] 1) (𝓝 1) := by
  rw [eq_e, eq_h]
  exact physical_light_line modified localExpansion ka

theorem disk {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) (hn : second (-1) j ≠ 0) :
    Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 :=
  Shapes.cylinder_shape ordinary hj hz hn

end
end Cavity.Series
