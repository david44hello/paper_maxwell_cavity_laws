-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Acceleration
public import Cavity.Proofs.PipeWeight

@[expose] public section

/-! Normalized monopole solution and its two radial moments.
The signed separation parameter d is the difference of squared
longitudinal and vacuum wavenumbers. -/
namespace Cavity.Radial
open Series Set PipeWeight
noncomputable section

theorem values (d : ℝ) : u d 0 = 1 ∧ v d 0 = 0 := by simp [u,v,t,initial]

theorem u_deriv (d r : ℝ) : HasDerivAt (u d) (d * v d r) r := first_deriv d r

theorem v_deriv (d r : ℝ) :
    HasDerivAt (v d) (u d r - family 1 (t d r) / 2) r := second_deriv d r

theorem equations (d r : ℝ) :
    HasDerivAt (u d) (d * v d r) r ∧
    HasDerivAt (fun s => s * v d s) (r * u d r) r := by
  refine ⟨u_deriv d r,?_⟩
  convert (hasDerivAt_id' r).mul (v_deriv d r) using 1
  unfold v
  ring

theorem cu (d : ℝ) : Continuous (u d) :=
  continuous_iff_continuousAt.mpr fun r => (u_deriv d r).continuousAt

theorem cv (d : ℝ) : Continuous (v d) :=
  continuous_iff_continuousAt.mpr fun r => (v_deriv d r).continuousAt

private theorem constant_interval {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Icc 0 a))
    (hd : ∀ r ∈ Ioo 0 a, HasDerivAt f 0 r) {r : ℝ} (hr : r ∈ Icc 0 a) :
    f r = f 0 := by
  have hp : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,hr.1.trans hr.2⟩
  have hz : ∀ y ∈ interior (Icc 0 a), HasDerivAt f 0 y := by rwa [interior_Icc]
  have diff : DifferentiableOn ℝ f (interior (Icc 0 a)) :=
    fun y hy => (hz y hy).differentiableAt.differentiableWithinAt
  have hi := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc diff
    (fun y hy => (hz y hy).deriv.ge)
  have hj := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc diff
    (fun y hy => (hz y hy).deriv.le)
  exact le_antisymm (hj hp hr hr.1) (hi hp hr hr.1)

/-- Uniqueness at the axis uses only continuity of the fields there.
The second field w is the magnetic azimuthal amplitude divided by k,
with the factor i absorbed. Apply separately to both quadratures. -/
theorem regular_solution {d a : ℝ} (e w : ℝ → ℝ)
    (he : ContinuousOn e (Icc 0 a)) (hw : ContinuousOn w (Icc 0 a))
    (de : ∀ r ∈ Ioo 0 a, HasDerivAt e (d * w r) r)
    (dw : ∀ r ∈ Ioo 0 a, HasDerivAt (fun s => s * w s) (r * e r) r)
    (hn : ∀ r ∈ Icc 0 a, u d r ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    e r = e 0 * u d r ∧ (0 < r → w r = e 0 * v d r) := by
  let F := fun x => e x * (x * v d x) - u d x * (x * w x)
  have hc : ContinuousOn F (Icc 0 a) :=
    (he.mul (continuousOn_id.mul (cv d).continuousOn)).sub
      ((cu d).continuousOn.mul (continuousOn_id.mul hw))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 a) : HasDerivAt F 0 x := by
    have h := ((de x hx).mul (equations d x).2).sub ((u_deriv d x).mul (dw x hx))
    convert h using 1
    ring
  have cross (x : ℝ) (hx : x ∈ Icc 0 a) (hp : 0 < x) : e x * v d x = u d x * w x := by
    have ht := constant_interval hc hd hx
    unfold F at ht
    apply mul_left_cancel₀ hp.ne'
    linarith
  have dq (x : ℝ) (hx : x ∈ Ioo 0 a) : HasDerivAt (fun y => e y / u d y) 0 x := by
    have h0 := hn x (Ioo_subset_Icc_self hx)
    convert (de x hx).div (u_deriv d x) h0 using 1
    rw [eq_div_iff (pow_ne_zero 2 h0)]
    linear_combination d * cross x (Ioo_subset_Icc_self hx) hx.1
  have hq := constant_interval (he.div (cu d).continuousOn hn) dq hr
  change e r / u d r = e 0 / u d 0 at hq
  rw [(values d).1, div_one, div_eq_iff (hn r hr)] at hq
  refine ⟨hq,fun hp => ?_⟩
  have h := cross r hr hp
  apply mul_left_cancel₀ (hn r hr)
  rw [hq] at h
  linarith

theorem long_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * u d r ^ 2) = a^2/2 * long (t d a) := by
  have hd (r : ℝ) : HasDerivAt (fun x => x^2/2 * long (t d x)) (r * u d r ^ 2) r := by
    have ht : HasDerivAt (t d) (d * r / 2) r := arg_deriv d r
    convert ((((hasDerivAt_id' r).pow 2).div_const 2).mul
      ((long_deriv (t d r)).comp r ht)) using 1
    · funext y; rfl
    simp only [Pi.pow_apply, Function.comp_apply]
    unfold u long t
    ring
  have hi : Continuous (fun r => r * u d r ^ 2) := continuous_id.mul ((cu d).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hi.intervalIntegrable _ _)]
  simp

theorem trans_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * v d r ^ 2) = a^4/8 * trans (t d a) := by
  by_cases h : d = 0
  · subst d
    simp only [v,t, zero_mul,zero_div,initial,PipeWeight.trans]
    norm_num [Nat.factorial]
    rw [show (fun r : ℝ => r * (r/2)^2) = (fun r => r^3 / 4) by funext r; ring]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  let P := fun x => x * (family 0 x * family 1 x - long x)
  have hd (r : ℝ) : HasDerivAt (fun x => P (t d x) * (2/d^2)) (r * v d r ^ 2) r := by
    have ht : HasDerivAt (t d) (d * r / 2) r := arg_deriv d r
    have hp : HasDerivAt P (t d r * family 1 (t d r) ^ 2) (t d r) := trans_primitive _
    convert (hp.comp r ht).mul_const (2/d^2) using 1
    · funext y; rfl
    unfold v t
    field_simp
    ring
  have hi : Continuous (fun r => r * v d r ^ 2) := continuous_id.mul ((cv d).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hi.intervalIntegrable _ _)]
  unfold P
  rw [radial_identity,show t d 0 = 0 by simp [t],zero_mul,zero_mul,sub_zero]
  unfold t
  field_simp
  ring

theorem weighted_energy (z k a : ℝ) :
    2 * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
         z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2) =
    a^2 * energy a k z := by
  rw [long_integral, trans_integral]
  unfold energy arg t
  ring

theorem factor_identity {k a z x : ℝ} (h : arg a k z = x^2/4) :
    energy a k z = eFactor (k*a) x ∧
    (k*a/2)^2 * PipeWeight.trans (arg a k z) = hFactor (k*a) x := by
  have hw : (z*a/2)^2 = x^2/4 + (k*a)^2/4 := by unfold arg at h; linarith
  rcases eq_or_ne x 0 with hx|hx
  · subst x
    unfold energy eFactor hFactor
    rw [h,hw]
    norm_num [long, PipeWeight.trans, initial, Nat.factorial]
    constructor <;> ring
  have hr : radial x = long (x^2/4) := by
    unfold radial first second long
    rw [one_mul]
    ring
  have hb : transverse x = (x^2/4) * PipeWeight.trans (x^2/4) := by
    rw [← radial_identity, transverse, hr]
    unfold first second
    rw [one_mul]
    field_simp
  unfold energy eFactor hFactor
  rw [h,hw,ite_eq_right hx,ite_eq_right hx,hr,hb]
  constructor <;> field_simp
  ring

theorem at_velocity {k a β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    arg a k (k/β) = argument (k*a) β ^ 2 / 4 := by
  have ht : 0 ≤ 1 - β^2 := by nlinarith
  unfold arg argument
  rw [div_pow, div_pow, mul_pow (k*a), Real.sq_sqrt ht]
  field_simp

theorem pipe_normalization {a k z : ℝ} :
    (2 * Real.pi * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
        z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2)) /
        u (z^2-k^2) a ^ 2 = weight a k z := by
  rw [weight, show u (z^2-k^2) a = family 0 (arg a k z) from rfl,
    show Real.pi * a^2 * energy a k z = Real.pi * (a^2 * energy a k z) by ring,
    ← weighted_energy]
  ring

theorem energy_factors {a k β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    let z := k/β
    let d := z^2-k^2
    2 * ((∫ r in (0:ℝ)..a, r * u d r ^ 2) + z^2 * ∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * eFactor (k*a) (argument (k*a) β) ∧
    2 * k^2 * (∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * hFactor (k*a) (argument (k*a) β) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := factor_identity (at_velocity (k := k) (a := a) hb hl)
  rw [weighted_energy, h₁, ← h₂, trans_integral]
  unfold arg t
  exact ⟨rfl, by ring⟩

/-- The radial integrals and orthogonal complement energy are enough.
The closed Bessel expression is a conclusion here. -/
theorem shunt (m : Cell) (n : ℤ) (standing : Bool)
    (hp : standing = true → HasPartner m.electric (0,n))
    {L k a β ε η te : ℝ} (A : ℂ)
    (hL : 0 < L) (hk : 0 < k) (ha : 0 < a) (hb : 0 < β) (hl : β ≤ 1)
    (he : 0 < ε) (hη : 0 < η) (hv : ε * η * m.omega = k)
    (hU : 0 < m.energy) (ht : 0 ≤ te)
    (hmode : m.electric.mode (0,n) = ε * Real.pi * L / 2 * ‖A‖ ^ 2 *
      ((∫ r in (0:ℝ)..a, r * u ((k/β)^2-k^2) r ^ 2) +
       (k/β)^2 * ∫ r in (0:ℝ)..a, r * v ((k/β)^2-k^2) r ^ 2) + te) :
    let RQ := ‖(L:ℂ)*A‖^2 / (m.omega * m.energy)
    let factor := eFactor (k*a) (argument (k*a) β)
    RQ ≤ wave standing * (η * (k*L)) / (Real.pi * (k*a)^2 * factor) ∧
    RQ / L ≤ wave standing * (η*k) / (Real.pi * (k*a)^2 * factor) := by
  have hx : 0 ≤ argument (k*a) β := by unfold argument; positivity
  have hf : 0 < eFactor (k*a) (argument (k*a) β) := by
    rw [eq_e]
    exact (modified.phi_pos (mul_pos hk ha) hx).1
  have hi := (energy_factors (a := a) (k := k) hb hl).1
  have hm : m.electric.mode (0,n) =
      ε * Real.pi * a ^ 2 * L / 4 * ‖A‖ ^ 2 * eFactor (k*a) (argument (k*a) β) + te := by
    rw [hmode]
    linear_combination (ε * Real.pi * L * ‖A‖ ^ 2 / 4) * hi
  let data : Acceleration m := ⟨n,standing,hp,L,a,k,ε,η,hL,ha,hk,he,hη,hv,hU,A,
    eFactor (k*a) (argument (k*a) β),hf,te,ht,hm⟩
  exact ⟨data.bound,data.length_bound⟩

end
end Cavity.Radial
