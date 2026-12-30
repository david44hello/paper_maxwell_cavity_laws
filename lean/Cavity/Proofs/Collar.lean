-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.HOM

@[expose] public section

/-! A radial cutoff and the two support calculations behind the
extension of the pipe difference. A cell test restricted to the pipe
can be cut off inside its wall. Both the test and its curl are
unchanged in a neighborhood of the larger beam. -/
namespace Cavity.Collar
open PipeEnergy MeasureTheory Set Filter Real Inductance
open scoped RealInnerProductSpace Topology
noncomputable section

theorem flat {b a r : ℝ} (hab : b < a) (hr : r ≤ b) :
    cutoff b a =ᶠ[𝓝 r] fun _ => 1 := by
  filter_upwards [eventually_lt_nhds (show r < b+(a-b)/4 by linarith)] with t ht
  have h : 1 ≤ (a - (a-b)/4 - t) / ((a-b)/2) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  rw [cutoff,min_eq_left h,max_eq_right zero_le_one]

theorem outer {b a r : ℝ} (hab : b < a) (hr : a ≤ r) :
    cutoff b a =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [eventually_gt_nhds (show a-(a-b)/4 < r by linarith)] with t ht
  have h : (a - (a-b)/4 - t) / ((a-b)/2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h)

theorem lipschitz (a b : ℝ) : ∃ K, LipschitzWith K (cutoff b a) := by
  have hl := (LipschitzWith.const (a-(a-b)/4)).sub (LipschitzWith.id (α := ℝ))
  have hm := (ContinuousLinearMap.mul ℝ ℝ ((a-b)/2)⁻¹).lipschitzWith.comp hl
  have h := (hm.const_min 1).const_max 0
  rw [show cutoff b a = fun x => max 0 (min 1 (((a-b)/2)⁻¹ * (a-(a-b)/4-x))) by
    funext x
    rw [cutoff,div_eq_mul_inv,mul_comm]]
  exact ⟨_,h⟩

theorem supported (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    current dip b r θ - current dip c r θ = 0 ∧
    (fun s => potential dip μ b a s θ - potential dip μ c a s θ) =ᶠ[𝓝 r] fun _ => 0 := by
  refine ⟨by simp [current,not_le.mpr (hbc.trans hr),not_le.mpr hr],?_⟩
  filter_upwards [eventually_gt_nhds hr] with s hs
  have h := exterior_agreement μ b c a s θ hb hbc hca hs.le
  cases dip <;> simp [potential,h.1,h.2.2]

theorem supported_derivative (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    HasDerivAt (fun s => potential dip μ b a s θ - potential dip μ c a s θ) 0 r := by
  exact (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq (supported dip μ θ hb hbc hca hr).2

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
  {V W H K P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The weak localization follows from local action of the curl,
the product rule for the cutoff, and the integral representations.
The construction of the test map in the admissible spaces remains an input. -/
theorem localized {C : V →ₗ[ℝ] H} {D : W →ₗ[ℝ] K}
    (E : CurlExtension C D) (R : W →ₗ[ℝ] V) (d : V) (F : W)
    (dip : Bool) {b c a : ℝ} (μ : ℝ) (hb : 0 < b) (hbc : b < c) (hca : c < a)
    (r θ : X → ℝ) (axial : W → X → ℝ) (curl : W → X → P)
    (pair : ∀ B, ⟪D (E.extend d),D B⟫ = ∫ x, ⟪curl (E.extend d) x,curl B x⟫ ∂ν)
    (src : ∀ B, ⟪F,B⟫ = ∫ x,
      (current dip b (r x) (θ x) - current dip c (r x) (θ x)) * axial B x ∂ν)
    (locality : ∀ᵐ x ∂ν, ((fun t => potential dip μ b a t (θ x) -
      potential dip μ c a t (θ x)) =ᶠ[𝓝 (r x)] fun _ => 0) → curl (E.extend d) x = 0)
    (restrict : ∀ B, ∀ᵐ x ∂ν,
      axial (E.extend (R B)) x = cutoff c a (r x) * axial B x ∧
      (HasDerivAt (cutoff c a) 0 (r x) →
        curl (E.extend (R B)) x = cutoff c a (r x) • curl B x)) :
    E.Localized R d F := by
  constructor
  · intro B
    rw [map_sub,inner_sub_right,pair,pair,sub_eq_zero]
    apply integral_congr_ae
    filter_upwards [locality,restrict B] with x hx hB
    rcases le_or_gt (r x) c with hr|hr
    · have h := flat hca hr
      have hd := (hasDerivAt_const (r x) (1:ℝ)).congr_of_eventuallyEq h
      rw [hB.2 hd,h.eq_of_nhds,one_smul]
    · rw [hx (supported dip μ (θ x) hb hbc hca hr).2,inner_zero_left,inner_zero_left]
  · intro B
    rw [inner_sub_right,src,src,sub_eq_zero]
    apply integral_congr_ae
    filter_upwards [restrict B] with x hB
    rcases le_or_gt (r x) c with hr|hr
    · rw [hB.1,(flat hca hr).eq_of_nhds,one_mul]
    · rw [(supported dip μ (θ x) hb hbc hca hr).1,zero_mul,zero_mul]

end
end Cavity.Collar
