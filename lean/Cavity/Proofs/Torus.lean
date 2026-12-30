-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Floquet
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Fourier analysis in normalized angle and axial position. A half-open
period gives a measurable choice of coordinates. The phase twist need
not be a continuous function on the quotient. -/

open MeasureTheory UnitAddTorus
namespace Cavity.Torus
noncomputable section

theorem measurable_coordinate (i : Fin 2) : Measurable (fun x => coordinate x i) := by
  exact measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIoc 1 (-(1:ℝ)/2)).measurable.comp (measurable_pi_apply i))

theorem measurable_twist (ψ : ℝ) : Measurable (twist ψ) := by
  have := measurable_coordinate 1
  unfold twist
  fun_prop

theorem unit_twist (ψ : ℝ) (x : Plane) : ‖twist ψ x‖ = 1 := by
  simp [twist, Complex.norm_exp]

theorem monomial (n : Fin 2 → ℤ) (x : Plane) :
    mFourier (-n) x = Complex.exp (-Complex.I *
      (2 * Real.pi * n 0 * coordinate x 0 + 2 * Real.pi * n 1 * coordinate x 1 : ℝ)) := by
  have h (i : Fin 2) : AddCircle.fourier ((-n) i) (x i) =
      Complex.exp (2 * Real.pi * Complex.I * (-n i) * coordinate x i / (1:ℝ)) := by
    simpa only [Pi.neg_apply, Int.cast_neg, coordinate, AddCircle.coe_equivIoc] using
      (AddCircle.fourier_coe_apply (T := 1) (n := (-n) i) (x := coordinate x i))
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, h, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_coeff (ψ L : ℝ) (hL : L ≠ 0) (i : Index) (f : Plane → ℂ) :
    coeff ψ i f = ∫ x, f x * Complex.exp (-Complex.I *
      ((i.1 : ℝ) * angle x + axial ψ L i * height L x : ℝ)) ∂average := by
  unfold coeff mFourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, monomial, twist, ← mul_assoc, ← Complex.exp_add, mul_comm _ (f x)]
  congr 2
  simp [angle, height, axial, finTwoArrowEquiv]
  field_simp
  ring

theorem coefficient_eq (L : ℝ) (hL : L ≠ 0) (anti : Bool) (i : Index) (f : Plane → ℂ) :
    coeff (if anti then Real.pi else 0) i f =
      Floquet.coefficient average angle (height L) L anti i f := by
  rw [integral_coeff _ L hL]
  rfl

theorem parseval (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    HasSum (fun i => ‖coeff ψ i f‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂average) := by
  let g := fun x => twist ψ x * f x
  have hn (x) : ‖g x‖ = ‖f x‖ := by simp [g, unit_twist]
  have hg : MemLp g 2 average :=
    hf.of_le ((measurable_twist ψ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => (hn x).le)
  have hs := hasSum_sq_mFourierCoeff (hg.toLp g)
  have ha := hg.coeFn_toLp
  have eq (n : Fin 2 → ℤ) : mFourierCoeff (hg.toLp g) n = mFourierCoeff g n := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  have en : (∫ x, ‖hg.toLp g x‖ ^ 2 ∂average) = ∫ x, ‖f x‖ ^ 2 ∂average := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx, hn]
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  rw [← en]
  refine hs.congr_fun fun n => ?_
  simp only [Function.comp_def, coeff, Equiv.symm_apply_apply, eq, g]

variable {R : Type*} [MeasurableSpace R] (ρ : Measure R)

theorem nonneg (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (i : Index) :
    0 ≤ modes ρ ψ f i := by
  exact integral_nonneg fun r => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem measurable_density (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) :
    AEStronglyMeasurable (density ψ f i) ρ := by
  have hc (j : Fin 3) : AEStronglyMeasurable (fun r => coeff ψ i (f r j)) ρ := by
    have hm : Measurable (fun x : Plane =>
        mFourier (-((finTwoArrowEquiv ℤ).symm i)) x) :=
      (mFourier _).continuous.measurable
    exact (hm.aestronglyMeasurable.comp_snd.mul
      ((measurable_twist ψ).aestronglyMeasurable.comp_snd.mul
       (hf j).aestronglyMeasurable)).integral_prod_right'
  unfold density
  simp only [Fin.sum_univ_three]
  exact (((hc 0).norm.pow 2).add ((hc 1).norm.pow 2)).add ((hc 2).norm.pow 2)

theorem fiber [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (hf : finite ρ f) :
    Integrable (fun p : R × Plane => ∑ j : Fin 3, ‖f p.1 j p.2‖ ^ 2) (ρ.prod average) ∧
    ∀ᵐ r ∂ρ, HasSum (fun i => density ψ f i r)
      (∫ x, ∑ j : Fin 3, ‖f r j x‖ ^ 2 ∂average) := by
  have hj (j : Fin 3) : Integrable (fun p : R × Plane => ‖f p.1 j p.2‖ ^ 2)
      (ρ.prod average) :=
    (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).mp (hf j)
  have hi : Integrable (fun p : R × Plane => ∑ j : Fin 3, ‖f p.1 j p.2‖ ^ 2)
      (ρ.prod average) := by
    simp only [Fin.sum_univ_three]
    exact ((hj 0).add (hj 1)).add (hj 2)
  have hs : ∀ᵐ r ∂ρ, HasSum (fun i => density ψ f i r)
      (∫ x, ∑ j : Fin 3, ‖f r j x‖ ^ 2 ∂average) := by
    have ha (j : Fin 3) : ∀ᵐ r ∂ρ, MemLp (f r j) 2 average := by
      filter_upwards [(hf j).aestronglyMeasurable.prodMk_left,
        (hj j).prod_right_ae] with r hr hx
      exact (memLp_two_iff_integrable_sq_norm hr).mpr hx
    filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr (fun j => (hj j).prod_right_ae)]
      with r hr ht
    rw [integral_finsetSum _ (fun j _ => ht j)]
    simp only [density, Fin.sum_univ_three]
    exact ((parseval ψ _ (hr 0)).add (parseval ψ _ (hr 1))).add (parseval ψ _ (hr 2))
  exact ⟨hi,hs⟩

theorem integrable_density [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) : Integrable (density ψ f i) ρ := by
  obtain ⟨hi,hs⟩ := fiber ρ ψ f hf
  apply hi.integral_prod_left.mono' (measurable_density ρ ψ f hf i)
  filter_upwards [hs] with r hr
  have hp (j : Index) : 0 ≤ density ψ f j r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (hp i)]
  simpa only [Finset.sum_singleton] using sum_le_hasSum {i} (fun j _ => hp j) hr

theorem integrated [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) : HasSum (modes ρ ψ f) (energy ρ f) := by
  obtain ⟨hi,hs⟩ := fiber ρ ψ f hf
  unfold energy modes
  rw [integral_prod _ hi]
  refine hasSum_integral_of_dominated_convergence (density ψ f)
    (measurable_density ρ ψ f hf) ?_ ?_ ?_ hs
  · intro i
    filter_upwards with r
    have hp : 0 ≤ density ψ f i r := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hp]
  · filter_upwards [hs] with r hr using hr.summable
  · exact hi.integral_prod_left.congr (hs.mono fun r hr => hr.tsum_eq.symm)

theorem real_modes (L : ℝ) (hL : L ≠ 0) (anti : Bool) (f : R → Fin 3 → Plane → ℂ) :
    modes ρ (if anti then Real.pi else 0) f =
      Floquet.harmonic average ρ angle (height L) L anti f := by
  funext i
  simp only [modes, density, coefficient_eq L hL, Floquet.harmonic]

theorem expansion (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    ∃ g : Lp ℂ 2 average, g =ᵐ[average] (fun x => twist ψ x * f x) ∧
      HasSum (fun i => coeff ψ i f • mFourierLp 2 ((finTwoArrowEquiv ℤ).symm i)) g := by
  let g := fun x => twist ψ x * f x
  have hg : MemLp g 2 average :=
    hf.of_le ((measurable_twist ψ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simp [g, unit_twist])
  refine ⟨hg.toLp g, hg.coeFn_toLp, (finTwoArrowEquiv ℤ).hasSum_iff.mp ?_⟩
  refine (hasSum_mFourier_series_L2 (hg.toLp g)).congr_fun fun n => ?_
  simp only [Function.comp_def, coeff, Equiv.symm_apply_apply]
  have eq : mFourierCoeff (hg.toLp g) n = mFourierCoeff g n := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [eq]

theorem phase_selection {ψ : ℝ} (lo : -Real.pi < ψ) (hi : ψ ≤ Real.pi)
    (x y : ℝ) (nx : x ≠ 0)
    (bloch : (y:ℂ) = Complex.exp (ψ * Complex.I) * (x:ℂ)) :
    ψ = 0 ∨ ψ = Real.pi := by
  rcases hi.eq_or_lt with he | hl
  · exact .inr he
  have him := congrArg Complex.im bloch
  simp [Complex.exp_mul_I, Complex.mul_im, nx] at him
  exact .inl ((Real.sin_eq_zero_iff_of_lt_of_lt lo hl).mp him)

theorem paired (ψ L : ℝ) (hL : L ≠ 0) (hψ : ψ = 0 ∨ ψ = Real.pi)
    (f : R → Fin 3 → Plane → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hf : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, f r j x = b * star (f r j x)) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      ∀ i, modes ρ ψ f (partner anti i) = modes ρ ψ f i := by
  obtain ⟨a,ha⟩ : ∃ a : Bool, ψ = (if a then Real.pi else 0) := by
    rcases hψ with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨a,ha,fun i => ?_⟩
  rw [ha, real_modes ρ L hL]
  exact Floquet.paired average ρ angle (height L) L a i f b hb hf

/-- No Parseval or spectral data are assumed here. The two measures
include the radial Jacobian and the respective material weights. -/
theorem floor [SFinite ρ] (σ : Measure R) [SFinite σ] (ψ : ℝ)
    (e h : R → Fin 3 → Plane → ℂ) (he : finite ρ e) (hh : finite σ h)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : energy ρ e + u = energy σ h + v) (s : Set Index) :
    2 * max (∑' i : s, modes ρ ψ e i) (∑' i : s, modes σ ψ h i) ≤
      2 * max (energy ρ e) (energy σ h) ∧
    2 * max (energy ρ e) (energy σ h) ≤ (energy ρ e + u) + (energy σ h + v) := by
  let electric : Spectrum := ⟨_,nonneg ρ ψ e,_,integrated ρ ψ e he,u,hu⟩
  let magnetic : Spectrum := ⟨_,nonneg σ ψ h,_,integrated σ ψ h hh,v,hv⟩
  let m : Cell := ⟨electric, magnetic, 1, one_pos, congrArg (1 * ·) eq.symm⟩
  exact ⟨(projected m s).2.2, (projected m s).2.1⟩

end
end Cavity.Torus
