-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Frequency
public import Cavity.Proofs.Symmetry

@[expose] public section

/-! The two window peaks separate as k₀ L grows. The estimates allow
both the length and the synchronous wavenumber to vary. The ramp width,
vacuum wavenumber and radius are held fixed. -/
namespace Cavity.Separation
open FinitePipe MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

theorem first_bound {L δ : ℝ} (y : ℝ) :
    |y| * |window L δ y| ≤ 2 := by
  have he : y * window L δ y = 2 * sin ((L+δ)*y/2) * sinc (δ*y/2) := by
    rw [← sinc_product,window]
    ring
  rw [← abs_mul,he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
    (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))

theorem tail {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    y^2 * window L δ y ^ 2 * (1+|y|) ≤ 4+8/δ := by
  have h := first_bound (L := L) (δ := δ) y
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,sq_abs] at h₁
  have h₂ := mul_le_mul (window_bounds hl hd y).2 h (by positivity) (by positivity)
  rw [show y^2 * |window L δ y| * (|y| * |window L δ y|) =
       y^2 * window L δ y ^ 2 * |y| by rw [← sq_abs (window L δ y)];ring] at h₂
  rw [mul_add,mul_one]
  exact add_le_add (by norm_num at h₁;exact h₁) (h₂.trans_eq (by ring))

theorem sinc_near : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc (0:ℝ) b, 1/2 ≤ sinc t := by
  have h := (continuous_sinc.tendsto 0).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < sinc 0 by norm_num))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b/2, half_pos hb, fun t ht => le_of_lt (hb' ?_)⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hb)

theorem diagonal_lower {W : ℝ → ℝ} {B b L δ q : ℝ}
    (hw : ∀ x, 0 < W x) (hb : 0 < b) (hB : 0 < B)
    (large : ∀ x, W x ≤ B) (hs : ∀ y ∈ Icc (0:ℝ) b, 1/2 ≤ sinc y)
    (hl : 0 < L) (hd : 0 < δ)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    b / (8*B) * L ≤ diag W L δ q := by
  let R := 2*b/(L+δ)
  let c := ((L+δ)/4)^2 / B
  have hr : 0 < R := by unfold R; positivity
  have lo (x : ℝ) (hx : x ∈ Icc q (q+R)) : c ≤ peak L δ q x ^ 2 / W x := by
    have h : 0 ≤ x-q := sub_nonneg.mpr hx.1
    have h' : x-q ≤ 2*b/(L+δ) := by change x-q ≤ R; linarith [hx.2]
    have h₁ : (L+δ)*(x-q)/2 ≤ b := by
      linarith only [(le_div_iff₀ (by positivity : 0 < L+δ)).mp h']
    have h₂ : δ*(x-q)/2 ≤ b := by nlinarith [mul_nonneg hl.le h]
    have h₃ : (L+δ)/4 ≤ peak L δ q x := by
      unfold peak window
      have h₄ := hs _ ⟨by positivity,h₁⟩
      have h₅ := hs _ ⟨by positivity,h₂⟩
      rw [mul_assoc]
      have h₆ := mul_le_mul h₄ h₅ (by norm_num) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left h₆ (add_pos hl hd).le]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ 2) hB.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (hw x) (large x))
  calc
    _ ≤ ∫ _x in Icc q (q+R), c := by
      rw [setIntegral_const,volume_real_Icc_of_le (by linarith),add_sub_cancel_left,smul_eq_mul]
      unfold R c
      field_simp
      nlinarith
    _ ≤ ∫ x in Icc q (q+R), peak L δ q x ^ 2 / W x :=
      setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc lo
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun x =>
      div_nonneg (sq_nonneg _) (hw x).le)

theorem far_peak {W : ℝ → ℝ} {C L δ q x : ℝ}
    (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (hx : x ≤ 0) :
    peak L δ q x ^ 2 / W x ≤ majorant C δ q x := by
  have hb : q^2 + x^2 ≤ (x-q)^2 := by nlinarith
  have he : |x| ≤ |x-q| := by
    rw [abs_of_nonpos hx,abs_of_nonpos (by linarith : x-q ≤ 0)]
    linarith
  have hm : majorant C δ q x = C*(4+8/δ)/(q^2+x^2) := by
    unfold majorant
    field_simp
  rw [hm,le_div_iff₀ (by positivity)]
  have h := (hg x).trans (mul_le_mul_of_nonneg_left (add_le_add_right he 1) hc.le)
  unfold peak
  calc
    _ = (1 / W x) * (q^2 + x^2) * window L δ (x-q)^2 := by ring
    _ ≤ C * (1 + |x-q|) * (x-q)^2 * window L δ (x-q)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul h hb (by positivity) (by positivity))
        (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (tail hl hd (x-q)) hc.le]

theorem cross_bound {W : ℝ → ℝ} {C L δ q t : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (ht : 0 < t)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    2*t * |cross W L δ q| ≤ 2*t^2 * diag W L δ q +
      C*(4+8/δ) * (∫ x : ℝ, (1+x^2)⁻¹) / q := by
  let g := peak L δ q
  let d := fun x => g x ^ 2 / W x
  have hm : Integrable (majorant C δ q) :=
    (integrable_inv_one_add_sq.comp_div hq.ne').const_mul _
  have hmi : (∫ x, majorant C δ q x) = C*(4+8/δ) * (∫ x : ℝ, (1+x^2)⁻¹) / q := by
    unfold majorant
    rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹),
      abs_of_pos hq,smul_eq_mul]
    field_simp
  have hdi : Integrable (fun x => d x + d (-x)) := hi.add hi.comp_neg
  have hb : ‖∫ x, 2*t * (g x * g (-x) / W x)‖ ≤
      ∫ x, t^2 * (d x + d (-x)) + majorant C δ q x := by
    apply norm_integral_le_of_norm_le ((hdi.const_mul _).add hm)
    filter_upwards with x
    have hw' := hw x
    rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < 2*t),
      abs_div,abs_of_pos hw',abs_mul]
    have h (a b : ℝ) (hfar : b^2 / W x ≤ majorant C δ q x) :
        2*t * (|a| * |b| / W x) ≤ t^2 * (a^2/W x + b^2/W x) + majorant C δ q x := by
      refine le_trans ?_ (add_le_add le_rfl hfar)
      field_simp
      nlinarith only [sq_nonneg (t*|a| - |b|),sq_abs b,
        congrArg (fun z => t^2*z) (sq_abs a),sq_nonneg (t*b)]
    simp only [Pi.add_apply,d,he]
    rcases le_total 0 x with hx|hx
    · apply h
      have hf := far_peak hc hg hl hd hq (neg_nonpos.mpr hx)
      simpa [majorant,he,g,neg_div] using hf
    · rw [mul_comm |g x|,add_comm (g x ^ 2 / W x)]
      exact h _ _ (far_peak hc hg hl hd hq hx)
  rw [integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*t),
    integral_add (hdi.const_mul _) hm,hmi,integral_const_mul,integral_add hi hi.comp_neg,
    integral_neg_eq_self d volume] at hb
  change 2*t * |cross W L δ q| ≤ t^2 * (diag W L δ q + diag W L δ q) + _ at hb
  linarith only [hb]

theorem decay {W : ℝ → ℝ} {C B δ : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hB : 0 < B) (large : ∀ x, W x ≤ B) (hd : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      Integrable (fun x => peak L δ q x ^ 2 / W x) →
      0 < diag W L δ q ∧ |cross W L δ q| < ε * diag W L δ q := by
  obtain ⟨b,hb,hs⟩ := sinc_near
  let m := b / (8*B)
  have hm : 0 < m := by unfold m; positivity
  let t := ε/2
  have ht : 0 < t := half_pos hε
  let N := C*(4+8/δ) * (∫ x : ℝ, (1+x^2)⁻¹)
  refine ⟨N/(2*t^2*m),?_⟩
  intro L q hl hq hR hi
  have h₁ : m*L ≤ diag W L δ q := diagonal_lower hw hb hB large hs hl hd hi
  have h₂ := cross_bound hw he hc hg hl hd hq ht hi
  have h₃ : N/q < 2*t^2 * (m*L) := by
    rw [div_lt_iff₀ hq]
    rw [div_lt_iff₀ (by positivity)] at hR
    linarith only [hR]
  have h₄ := h₃.trans_le (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*t^2))
  refine ⟨lt_of_lt_of_le (by positivity) h₁,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*t)
  unfold N at h₄
  unfold t at h₂ h₄ ⊢
  linarith only [h₂,h₄]

theorem bounded {a k : ℝ} (ha : 0 < a) (hc : Continuous (PipeWeight.weight a k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, PipeWeight.weight a k x ≤ B := by
  have ht := (PipeWeight.high_frequency ha k).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -|r|-1) (b := |r|+1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x
  rcases le_or_gt |x| (|r|+1) with hx|hx
  · have hmem : x ∈ Icc (-|r|-1) (|r|+1) :=
      ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩
    exact (le_trans (le_abs_self _) (by simpa using hM x hmem)).trans (le_max_left _ _)
  · have hx' : 0 < |x| := by linarith [abs_nonneg r]
    have hf := hr |x| (by linarith [le_abs_self r])
    change |x| * PipeWeight.weight a k |x| / |x| < 1 at hf
    rw [mul_div_cancel_left₀ _ hx'.ne'] at hf
    have he : PipeWeight.weight a k |x| = PipeWeight.weight a k x := by
      simp [PipeWeight.weight,PipeWeight.energy,PipeWeight.arg,mul_pow,div_pow]
    rw [he] at hf
    exact hf.le.trans (le_max_right _ _)

/-- Uniform relative decay in the product k₀ L. The common factor
1/(2π) cancels from the ratio. -/
theorem relative {a k j δ ε : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      0 < diag (PipeWeight.weight a k) L δ q ∧
      |cross (PipeWeight.weight a k) L δ q| / diag (PipeWeight.weight a k) L δ q < ε := by
  have hn := PipeWeight.regular_denominator ha hk hj cut
  have hw := fun x => PipeWeight.positive ha (hn x)
  have he (x : ℝ) : PipeWeight.weight a k (-x) = PipeWeight.weight a k x := by
    simp [PipeWeight.weight,PipeWeight.energy,PipeWeight.arg,mul_pow,div_pow]
  obtain ⟨B,hB,hlarge⟩ := bounded ha (PipeWeight.continuous_weight hn)
  obtain ⟨w⟩ := PipeWeight.translated ha hk hj cut 0
  have hg (x : ℝ) : 1 / PipeWeight.weight a k x ≤ w.C * (1 + |x|) := by
    simpa only [add_zero] using w.growth x
  obtain ⟨R,hR⟩ := decay hw he w.Cpos hg hB hlarge hd hε
  refine ⟨R,?_⟩
  intro L q hl hq hp
  obtain ⟨wq⟩ := PipeWeight.translated ha hk hj cut q
  have hi := (cost_integrable wq hl hd).comp_add_right (-q)
  have hj' : Integrable (fun x => peak L δ q x ^ 2 / PipeWeight.weight a k x) := by
    simpa only [peak,sub_eq_add_neg,neg_add_cancel_right] using hi
  obtain ⟨h₁,h₂⟩ := hR L q hl hq hp hj'
  exact ⟨h₁,(div_lt_iff₀ h₁).mpr h₂⟩

end
end Cavity.Separation
