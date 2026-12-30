-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Terminal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! A uniform solution of the jacket equations. Integrating out the
longitudinal field first makes the equation for the magnetic field a
contraction for sufficiently small thickness. A single fixed point
gives continuity in all parameters, including thickness zero. -/
namespace Cavity.Jacket
open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section

section Volterra
variable {X : Type} [TopologicalSpace X]

abbrev Time := Icc (0:ℝ) 1
abbrev Family (Y : Type) [TopologicalSpace Y] := C(Y × Time, ℝ)

def atTime (f : Family X) (p : X) (t : ℝ) : ℝ :=
  f (p,projIcc 0 1 zero_le_one t)

theorem time_cont (f : Family X) (p : X) : Continuous (atTime f p) := by
  unfold atTime
  fun_prop

theorem time_value (f : Family X) (p : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    atTime f p t = f (p,⟨t,ht⟩) := by
  rw [atTime,projIcc_of_mem _ ht]

def primitive (f : Family X) : Family X where
  toFun p := ∫ s in (0:ℝ)..p.2.val, atTime f p.1 s
  continuous_toFun := by
    have hc : Continuous (atTime f).uncurry := by
      unfold Function.uncurry atTime
      fun_prop
    have hi := intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := atTime f) (μ := volume) (a₀ := 0) hc
    have hp : Continuous (fun q : X × Time => (q.1,q.2.val)) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    simpa only [Function.comp_def] using hi.comp hp

theorem primitive_value (f : Family X) (p : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    atTime (primitive f) p t = ∫ s in (0:ℝ)..t, atTime f p s := by
  rw [time_value _ _ ht]
  rfl

theorem primitive_deriv (f : Family X) (p : X) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (atTime (primitive f) p) (atTime f p t) t := by
  have hc := time_cont f p
  refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using primitive_value f p hs

variable [CompactSpace X]

theorem primitive_bound (f g : Family X) :
    ‖primitive f - primitive g‖ ≤ ‖f - g‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  rintro ⟨p,t⟩
  change ‖(∫ s in (0:ℝ)..t.val, atTime f p s) - ∫ s in (0:ℝ)..t.val, atTime g p s‖ ≤ _
  rw [← intervalIntegral.integral_sub ((time_cont f p).intervalIntegrable _ _)
    ((time_cont g p).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f - g‖)
    (fun s _ => (f - g).norm_coe_le_norm (p,projIcc 0 1 zero_le_one s))).trans ?_
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

theorem solve_family (A B D : Family X) (f₀ h₀ : ℝ)
    (small : ‖B‖ * ‖A‖ + ‖D‖ < 1) :
    ∃ f h : Family X,
      f = ContinuousMap.const _ f₀ + A * primitive h ∧
      h = ContinuousMap.const _ h₀ + primitive (B * f + D * h) := by
  let F := fun h => ContinuousMap.const _ f₀ + A * primitive h
  let H := fun h => ContinuousMap.const _ h₀ + primitive (B * F h + D * h)
  let K : ℝ≥0 := ⟨‖B‖ * ‖A‖ + ‖D‖,by positivity⟩
  have first (h g) : ‖F h - F g‖ ≤ ‖A‖ * ‖h-g‖ := by
    unfold F
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (primitive_bound h g) (norm_nonneg _))
  have hc : ContractingWith K H := by
    refine ⟨show K < 1 from small, LipschitzWith.of_dist_le_mul fun h g => ?_⟩
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    change ‖H h - H g‖ ≤ (‖B‖ * ‖A‖ + ‖D‖) * ‖h-g‖
    unfold H
    rw [add_sub_add_left_eq_sub]
    refine (primitive_bound _ _).trans ?_
    rw [add_sub_add_comm,← mul_sub,← mul_sub,add_mul,mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (first h g) (norm_nonneg _)))
      (norm_mul_le _ _))
  exact ⟨F (hc.fixedPoint H),hc.fixedPoint H,rfl,hc.fixedPoint_isFixedPt.symm⟩

end Volterra
section Parameters

abbrev Region (l u d : ℝ) := Icc l u × Icc 0 d

variable {l u d : ℝ}

def electricRate (k β : ℝ) : Family (Region l u d) where
  toFun p := -k * (p.1.1.val - p.1.2.val / β^2)
  continuous_toFun := by fun_prop

def magneticRate (k : ℝ) : Family (Region l u d) where
  toFun p := p.1.2.val * k
  continuous_toFun := by fun_prop

def damp {a : ℝ} (ha : 0 < a) : Family (Region l u d) where
  toFun p := -p.1.2.val / (a + p.1.2.val * p.2.val)
  continuous_toFun := by
    have hδ : Continuous (fun p : Region l u d × Time => p.1.2.val) := by fun_prop
    have ht : Continuous (fun p : Region l u d × Time => p.2.val) := by fun_prop
    refine hδ.neg.div (continuous_const.add (hδ.mul ht)) (fun p => ?_)
    exact (add_pos_of_pos_of_nonneg ha (mul_nonneg p.1.2.property.1 p.2.property.1)).ne'

theorem contraction {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : d * (k * (k * (|l| + |u| + 1/β^2)) + 1/a) < 1) :
    ‖magneticRate (l := l) (u := u) (d := d) k‖ *
      ‖electricRate (l := l) (u := u) (d := d) k β‖ +
      ‖damp (l := l) (u := u) (d := d) ha‖ < 1 := by
  have hA : ‖electricRate (l := l) (u := u) (d := d) k β‖ ≤ k*(|l|+|u|+1/β^2) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    rintro ⟨⟨⟨x,hx⟩,⟨δ,hδ⟩⟩,t⟩
    change ‖-k * (x-δ/β^2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hk]
    apply mul_le_mul_of_nonneg_left _ hk.le
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,neg_le_abs l,le_abs_self u,abs_nonneg l,abs_nonneg u]
    · rw [abs_of_nonneg (div_nonneg hδ.1 (sq_nonneg _))]
      exact div_le_div_of_nonneg_right (hδ.2.trans hd') (sq_nonneg _)
  have hB : ‖magneticRate (l := l) (u := u) (d := d) k‖ ≤ d*k := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro p
    change ‖p.1.2.val * k‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg p.1.2.property.1 hk.le)]
    exact mul_le_mul_of_nonneg_right p.1.2.property.2 hk.le
  have hD : ‖damp (l := l) (u := u) (d := d) ha‖ ≤ d/a := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro p
    have hz := mul_nonneg p.1.2.property.1 p.2.property.1
    change ‖-p.1.2.val / (a+p.1.2.val*p.2.val)‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg p.1.2.property.1,
      abs_of_pos (add_pos_of_pos_of_nonneg ha hz)]
    exact (div_le_div_of_nonneg_right p.1.2.property.2 (add_nonneg ha.le hz)).trans
      (div_le_div_of_nonneg_left hd.le ha (le_add_of_nonneg_right hz))
  exact (add_le_add (mul_le_mul hB hA (norm_nonneg _) (by positivity)) hD).trans_lt
    (by rw [← mul_one_div d a, mul_assoc d k, ← mul_add]; exact hs)

theorem solve_region {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (f₀ h₀ l u : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∃ f h : Family (Region l u d),
      f = ContinuousMap.const _ f₀ + electricRate k β * primitive h ∧
      h = ContinuousMap.const _ h₀ + primitive (magneticRate k * f + damp ha * h) := by
  let C := k * (k * (|l| + |u| + 1/β^2)) + 1/a
  have hp : 0 < C := by unfold C; positivity
  let d := 1/(1+C)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
  have hs : d * C < 1 := by unfold d; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith
  exact ⟨d,hd,solve_family _ _ _ f₀ h₀ (contraction ha hk hb hd hd' hs)⟩

theorem initial_zero (f : Family (Region l u d)) (p : Region l u d) :
    atTime (primitive f) p 0 = 0 := by
  rw [primitive_value _ _ (left_mem_Icc.mpr zero_le_one),intervalIntegral.integral_same]

theorem field_family {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (f₀ h₀ : ℝ) (hlu : l ≤ u) :
    ∃ d : ℝ, 0 < d ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ f h : ℝ → ℝ → ℝ → ℝ,
      (∀ δ, Continuous (fun x => f x δ 1)) ∧
      ∀ x ∈ Icc l u, ∀ δ ∈ Icc (0:ℝ) d,
        f x δ 0 = f₀ ∧ h x δ 0 = h₀ ∧
        Continuous (f x δ) ∧ Continuous (h x δ) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f x δ) (-k*(x-δ/β^2)*h x δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h x δ) (δ*(k*f x δ t-h x δ t/(a+δ*t))) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |f x δ t| ≤ M ∧ |h x δ t| ≤ M := by
  obtain ⟨d,hd,f,h,hf,hh⟩ := solve_region ha hk hb f₀ h₀ l u
  let P := fun (x δ : ℝ) => (projIcc l u hlu x,projIcc 0 d hd.le δ)
  let F := fun (x δ : ℝ) => atTime f (P x δ)
  let H := fun (x δ : ℝ) => atTime h (P x δ)
  refine ⟨d,hd,max ‖f‖ ‖h‖,le_max_of_le_left (norm_nonneg _),F,H,?_,?_⟩
  · intro δ
    unfold F P atTime
    fun_prop
  intro x hx δ hδ
  let p : Region l u d := P x δ
  have px : p.1.val = x := by simp [p,P,projIcc_of_mem _ hx]
  have pd : p.2.val = δ := by simp [p,P,projIcc_of_mem _ hδ]
  let g := magneticRate k * f + damp ha * h
  have fval : F x δ = fun t => f₀ + (-k*(x-δ/β^2)) * atTime (primitive h) p t := by
    funext t
    change f (p,projIcc 0 1 zero_le_one t) = _
    rw [hf]
    change f₀ + (-k*(p.1.val-p.2.val/β^2)) * atTime (primitive h) p t = _
    rw [px,pd]
  have hval : H x δ = fun t => h₀ + atTime (primitive g) p t := by
    funext t
    change h (p,projIcc 0 1 zero_le_one t) = _
    rw [hh]
    rfl
  refine ⟨?_,?_,time_cont f p,time_cont h p,?_,?_,?_⟩
  · simp only [fval,initial_zero,mul_zero,add_zero]
  · simp only [hval,initial_zero,add_zero]
  · intro t ht
    rw [fval]
    exact ((primitive_deriv h p ht).const_mul _).const_add _
  · intro t ht
    have hg : atTime g p t = δ * (k*F x δ t-H x δ t/(a+δ*t)) := by
      change p.2.val * k * F x δ t +
        (-p.2.val / (a+p.2.val*(projIcc 0 1 zero_le_one t).val)) * H x δ t = _
      rw [pd,projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      dsimp only
      ring
    have hd' := (primitive_deriv g p ht).const_add h₀
    rw [hg,← hval] at hd'
    exact hd'
  · intro t _
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact ⟨(f.norm_coe_le_norm _).trans (le_max_left _ _),
      (h.norm_coe_le_norm _).trans (le_max_right _ _)⟩

end Parameters

/-- Exact terminal zeros for a family solving the rescaled equations,
with uniform control up to both interfaces. -/
theorem exact_family {a k β f₀ h₀ l u : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hf₀ : 0 < f₀) (hh₀ : 0 < h₀)
    (hl : l < lambda0 f₀ k h₀) (hu : lambda0 f₀ k h₀ < u) :
    ∃ (f h : ℝ → ℝ → ℝ → ℝ) (M D : ℝ) (lam : ℝ → ℝ),
      Tuning (fun x δ => f x δ 1) l u (lambda0 f₀ k h₀) D lam ∧ 0 ≤ M ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        f (lam δ) δ 0 = f₀ ∧ h (lam δ) δ 0 = h₀ ∧ f (lam δ) δ 1 = 0 ∧
        Continuous (f (lam δ) δ) ∧ Continuous (h (lam δ) δ) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f (lam δ) δ)
          (-k*(lam δ-δ/β^2)*h (lam δ) δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h (lam δ) δ)
          (δ*(k*f (lam δ) δ t-h (lam δ) δ t/(a+δ*t))) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |f (lam δ) δ t| ≤ M ∧ |h (lam δ) δ t| ≤ M := by
  obtain ⟨d,hd,M,hm,f,h,hc,hdata⟩ := field_family ha hk hb f₀ h₀ (hl.trans hu).le
  let B := |l| + |u|
  let C := k*B*(k*M+M/a) + k*M/β^2
  have bound (x : ℝ) (hx : x ∈ Icc l u) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) d) :
      |f x δ 1 - (f₀ - k*x*h₀)| ≤ C*δ := by
    obtain ⟨h₁,h₂,fc,hc',df,dh,b⟩ := hdata x hx δ hδ
    have hx' : |x| ≤ B := by
      unfold B
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,neg_le_abs l,le_abs_self u,abs_nonneg u,abs_nonneg l]
    rw [← h₁,← h₂]
    exact terminal_bound hk ha hm hδ.1 hb hx' fc.continuousOn hc'.continuousOn df dh b
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Icc (0:ℝ) d := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with δ hδ hδ'
    exact ⟨le_of_lt hδ,hδ'.le⟩
  have hz (x : ℝ) (hx : x ∈ Icc l u) : f x 0 1 = f₀ - k*x*h₀ := by
    have hb' := bound x hx 0 (left_mem_Icc.mpr hd.le)
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hb'
    exact hb'
  obtain ⟨lam, ht⟩ := exists_tuning (F := fun x δ => f x δ 1) (C := C)
    hf₀ hk hh₀ hl hu hz (he.mono fun δ hδ =>
      ⟨(hc δ).continuousOn,fun x hx => bound x hx δ hδ⟩)
  refine ⟨f,h,M,_,lam,ht,hm,?_⟩
  filter_upwards [he,ht.exact_pec] with δ hδ hr
  obtain ⟨he₁,he₂,rest⟩ := hdata _ hr.1 δ hδ
  exact ⟨he₁,he₂,hr.2,rest⟩

end
end Cavity.Jacket
