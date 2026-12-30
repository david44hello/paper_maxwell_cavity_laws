-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.FinitePipe
public import Cavity.Proofs.Zero

@[expose] public section

/-! Both radial branches of the pipe weight are obtained by evaluating
one real analytic series at t = (z²-k²)a²/4. We bound the reciprocal
directly, without using Bessel asymptotics at infinity. -/

namespace Cavity.PipeWeight
open Series Set Real MeasureTheory
noncomputable section

theorem continuous_family (m : ℕ) : Continuous (family m) :=
  continuous_iff_continuousAt.mpr fun x => (derivative m x).continuousAt

theorem long_deriv (t : ℝ) : HasDerivAt long (family 1 t ^ 2) t := by
  have h := ((derivative 0 t).pow 2).sub ((hasDerivAt_id' t).mul ((derivative 1 t).pow 2))
  convert h using 1
  · funext x
    rfl
  simp only [Pi.pow_apply]
  norm_num
  linear_combination (-2 * (family 1 t)) * (recurrence t)

theorem radial_identity (t : ℝ) :
    family 0 t * family 1 t - long t = t * trans t := by
  unfold long trans
  linear_combination -family 0 t * recurrence t

theorem trans_primitive (t : ℝ) :
    HasDerivAt (fun x => x * (family 0 x * family 1 x - long x))
      (t * family 1 t ^ 2) t := by
  have hd := (hasDerivAt_id' t).mul
    (((derivative 0 t).mul (derivative 1 t)).sub (long_deriv t))
  convert hd using 1
  simp only [Pi.mul_apply, Pi.sub_apply]
  unfold long
  linear_combination family 0 t * recurrence t

theorem trans_nonneg (t : ℝ) : 0 ≤ trans t := by
  let f := fun x => x * (family 0 x * family 1 x - long x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (trans_primitive x).continuousAt
  have hd : Differentiable ℝ f := fun x => (trans_primitive x).differentiableAt
  have hf : f 0 = 0 := by simp [f]
  rcases lt_trichotomy t 0 with hn | hz | hp
  · have h : AntitoneOn f (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hc.continuousOn hd.differentiableOn
      intro x hx
      rw [show deriv f x = _ from (trans_primitive x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (interior_subset hx) (sq_nonneg _)
    have h0 := h (mem_Iic.mpr hn.le) (mem_Iic.mpr le_rfl) hn.le
    rw [hf] at h0
    unfold f at h0
    rw [radial_identity, ← mul_assoc] at h0
    exact nonneg_of_mul_nonneg_right h0 (mul_pos_of_neg_of_neg hn hn)
  · subst t
    norm_num [trans, initial, Nat.factorial]
  · have h : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn hd.differentiableOn
      intro x hx
      rw [show deriv f x = _ from (trans_primitive x).deriv]
      exact mul_nonneg (interior_subset hx) (sq_nonneg _)
    have h0 := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp.le) hp.le
    rw [hf] at h0
    unfold f at h0
    rw [radial_identity, ← mul_assoc] at h0
    exact nonneg_of_mul_nonneg_right h0 (mul_pos hp hp)

theorem long_lower {t : ℝ} (ht : 0 ≤ t) : 1 ≤ long t := by
  have hd : Differentiable ℝ long := fun x => (long_deriv x).differentiableAt
  have hm := monotone_of_deriv_nonneg hd (fun x => by
    rw [(long_deriv x).deriv]
    exact sq_nonneg _)
  simpa [long, initial] using hm ht

theorem cross_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t * family 1 t ≤ 2 * long t := by
  let f := fun x => x * (2 * long x - family 0 x * family 1 x)
  have hd (x : ℝ) : HasDerivAt f (long x) x := by
    convert (hasDerivAt_id' x).mul (((long_deriv x).const_mul 2).sub
      ((derivative 0 x).mul (derivative 1 x))) using 1
    simp only [Pi.mul_apply, Pi.sub_apply]
    unfold long
    linear_combination -(family 0 x) * recurrence x
  rcases ht.eq_or_lt with hz | hp
  · subst t; norm_num [initial, long]
  have hu : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hu.continuous.continuousOn hu.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact zero_le_one.trans (long_lower (interior_subset hx))
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [show f 0 = 0 by simp [f]] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp)

theorem ratio_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t ^ 2 ≤ (1 + 2 * √t) * long t := by
  have ha := long_lower ht
  have h := radial_identity t
  have hn : 0 ≤ family 0 t * family 1 t := by
    linarith [mul_nonneg ht (trans_nonneg t)]
  have hv : √t * family 1 t ^ 2 ≤ family 0 t * family 1 t := by
    apply le_of_sq_le_sq _ hn
    rw [mul_pow, sq_sqrt ht, mul_pow]
    have h₀ : t * family 1 t ^ 2 ≤ family 0 t ^ 2 := by unfold long at ha; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (family 1 t))]
  have h₁ := mul_le_mul_of_nonneg_left (hv.trans (cross_bound ht)) (Real.sqrt_nonneg t)
  rw [← mul_assoc, Real.mul_self_sqrt ht] at h₁
  unfold long at h₁ ⊢
  linarith

theorem regular_denominator {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    family 0 (arg a k z) ≠ 0 := by
  let t := arg a k z
  change family 0 t ≠ 0
  rcases le_or_gt 0 t with ht|ht
  · have h := long_lower ht
    intro hz
    unfold long at h
    rw [hz] at h
    nlinarith [mul_nonneg ht (sq_nonneg (family 1 t))]
  · intro he
    have hpos : 0 < -4*t := by linarith
    have hx := Real.sq_sqrt hpos.le
    have hl := Real.sqrt_pos.2 hpos
    have h0 : first (-1) (√(-4*t)) = 0 := by
      unfold first
      rw [hx, show (-1:ℝ) * (-4*t) / 4 = t by ring]
      exact he
    have hm := hj.2 (show √(-4*t) ∈ {x : ℝ | 0 < x ∧ first (-1) x = 0} from ⟨hl,h0⟩)
    have hu : √(-4*t) ≤ k*a := by
      apply le_of_sq_le_sq _ (mul_pos hk ha).le
      rw [hx]
      unfold t arg
      nlinarith [sq_nonneg (z*a)]
    exact (hu.trans_lt cut).not_ge hm

theorem comparison {a k z : ℝ} (ha : 0 < a) :
    family 0 (arg a k z) ^ 2 ≤ (1 + a*|z|) * energy a k z := by
  let t := arg a k z
  have he : long t ≤ energy a k z :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (trans_nonneg t))
  have hf : family 0 t ^ 2 ≤ (1 + a*|z|) * long t := by
    rcases le_or_gt 0 t with ht|ht
    · have b : 2 * √t ≤ a * |z| := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt ht, mul_pow a, sq_abs]
        unfold t arg
        nlinarith [sq_nonneg (k*a)]
      exact (ratio_bound ht).trans (mul_le_mul_of_nonneg_right
        (by linarith) (zero_le_one.trans (long_lower ht)))
    · have b : family 0 t ^ 2 ≤ long t := by
        unfold long
        linarith [mul_nonpos_of_nonpos_of_nonneg ht.le (sq_nonneg (family 1 t))]
      exact b.trans (le_mul_of_one_le_left ((sq_nonneg _).trans b)
        (le_add_of_nonneg_right (by positivity)))
  exact hf.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem positive {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    0 < weight a k z := by
  have hb := lt_of_lt_of_le (sq_pos_of_ne_zero hn) (comparison ha)
  have hp : 0 < energy a k z := pos_of_mul_pos_right hb (by positivity)
  unfold weight
  positivity

theorem reciprocal {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    1 / weight a k z ≤ (1 + a * |z|) / (π * a^2) := by
  have hp := positive ha hn
  have hs : 0 < family 0 (arg a k z) ^ 2 := by positivity
  rw [div_le_div_iff₀ hp (by positivity), weight, ← mul_div_assoc, le_div_iff₀ hs]
  have h := mul_le_mul_of_nonneg_left (comparison (k := k) (z := z) ha)
    (by positivity : 0 ≤ π*a^2)
  linarith

theorem continuous_weight {a k : ℝ}
    (hn : ∀ z, family 0 (arg a k z) ≠ 0) : Continuous (weight a k) := by
  have h0 := continuous_family 0
  have h1 := continuous_family 1
  have h2 := continuous_family 2
  unfold weight energy long trans
  have hc : Continuous (arg a k) := by unfold arg; fun_prop
  have ht : Continuous (fun z : ℝ => (z*a/2)^2) := by fun_prop
  have hl : Continuous (fun z => long (arg a k z)) :=
    ((h0.comp hc).pow 2).sub (hc.mul ((h1.comp hc).pow 2))
  have hr : Continuous (fun z => trans (arg a k z)) :=
    ((h1.comp hc).pow 2).sub ((h0.comp hc).mul (h2.comp hc))
  exact (continuous_const.mul (hl.add (ht.mul hr))).div
    ((h0.comp hc).pow 2) (fun z => pow_ne_zero 2 (hn z))

theorem translated {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (k₀ : ℝ) :
    Nonempty (FinitePipe.Weight (fun y => weight a k (y+k₀))) := by
  have hn := regular_denominator ha hk hj cut
  refine ⟨⟨fun y => positive ha (hn _), (continuous_weight hn).comp
    (continuous_id.add continuous_const), (1 + a*|k₀| + a) / (π*a^2), by positivity, ?_⟩⟩
  intro y
  refine (reciprocal ha (hn _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity : 0 < π*a^2)]
  have h := mul_le_mul_of_nonneg_left (abs_add_le y k₀) ha.le
  nlinarith [abs_nonneg y, mul_nonneg (mul_nonneg ha.le (abs_nonneg k₀)) (abs_nonneg y)]

theorem light_line {a k z : ℝ} (he : z^2 = k^2) :
    weight a k z = π*a^2*(1 + (k*a)^2/8) := by
  have h : arg a k z = 0 := by simp [arg, he]
  unfold weight energy long trans
  rw [h]
  norm_num [initial, Nat.factorial]
  left
  rw [div_pow, mul_pow, he]
  ring

theorem center (a k : ℝ) :
    weight a k 0 = π*a^2 * (first (-1) (k*a)^2 + second (-1) (k*a)^2) /
      first (-1) (k*a)^2 := by
  have h : arg a k 0 = (-1) * (k*a)^2/4 := by unfold arg; ring
  unfold weight energy long first second
  rw [h]
  ring

theorem exterior {a k z x : ℝ} (hx : 0 < x) (h : arg a k z = x^2/4) :
    weight a k z = π*a^2 * eFactor (k*a) x / first 1 x ^ 2 := by
  have hw : (z*a/2)^2 = x^2/4 + (k*a)^2/4 := by unfold arg at h; linarith
  have hr : radial x = long (x^2/4) := by
    unfold radial first second long
    rw [one_mul]
    ring
  have hb : transverse x = (x^2/4) * trans (x^2/4) := by
    rw [← radial_identity, transverse, hr]
    unfold first second
    rw [one_mul]
    field_simp
  unfold weight energy
  rw [h,hw,eFactor,ite_eq_right hx.ne',hr,hb,first,one_mul]
  congr 2
  field_simp

theorem denominator_pos {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    0 < family 0 (arg a k z) := by
  have hc : Continuous (fun x => family 0 (arg a k x)) :=
    (continuous_family 0).comp (by unfold arg; fun_prop : Continuous (arg a k))
  have he : family 0 (arg a k k) = 1 := by simp [arg,initial]
  by_contra! h
  rcases le_total k z with hle|hle
  · obtain ⟨x,_,hx⟩ := intermediate_value_Icc' hle hc.continuousOn
      (show (0:ℝ) ∈ Icc (family 0 (arg a k z)) (family 0 (arg a k k)) from
       ⟨h,by rw [he]; norm_num⟩)
    exact regular_denominator ha hk hj cut x hx
  · obtain ⟨x,_,hx⟩ := intermediate_value_Icc hle hc.continuousOn
      (show (0:ℝ) ∈ Icc (family 0 (arg a k z)) (family 0 (arg a k k)) from
       ⟨h,by rw [he]; norm_num⟩)
    exact regular_denominator ha hk hj cut x hx

/-- Every ramp width is admissible under the cutoff condition. Neither
weight positivity nor any asymptotic expansion is a hypothesis. -/
theorem finite_ceiling {a k j k₀ L ω ε U : ℝ} {V : ℂ} (F : ℝ → ℂ)
    (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hu : 0 < U)
    (hf : Integrable (fun y => weight a k (y+k₀) * ‖F y‖ ^ 2))
    (plancherel : ε / 2 * ((∫ y, weight a k (y+k₀) * ‖F y‖ ^ 2) / (2 * π)) ≤ U)
    (trace : ∀ δ, 0 < δ → (∫ y, F y * (FinitePipe.window L δ y : ℂ)) =
      ((2 * π * family 0 (arg a k k₀) : ℝ) : ℂ) * V) :
    let price := FinitePipe.cost L ω ε (family 0 (arg a k k₀)) (fun y => weight a k (y+k₀))
    (∀ δ, 0 < δ → Integrable (fun y => FinitePipe.window L δ y ^ 2 / weight a k (y+k₀))) ∧
    ‖V‖ ^ 2 / (ω * U) ≤ sInf (price '' Ioi 0) ∧ sInf (price '' Ioi 0) ≤ price 1 := by
  obtain ⟨w⟩ := translated ha hk hj cut k₀
  exact ⟨fun _ hd => FinitePipe.cost_integrable w hl hd,
    FinitePipe.ceiling w F hl ho he (denominator_pos ha hk hj cut k₀) hu hf plancherel trace⟩

end
end Cavity.PipeWeight
