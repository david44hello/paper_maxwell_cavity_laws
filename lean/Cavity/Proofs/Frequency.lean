-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.PipeWeight

@[expose] public section

/-! High-frequency behavior of the pipe trace weight. The identity
relating the two radial moments bounds the Bessel ratio directly. -/
namespace Cavity.PipeWeight
open Series Real Filter
open scoped Topology

theorem family_pos {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 < family m t := by
  rw [Series.split]
  apply add_pos_of_pos_of_nonneg (by positivity)
  exact tsum_nonneg fun n => by unfold term; positivity

theorem sector_bounds {t : ℝ} (ht : 0 ≤ t) :
    √t * family 1 t ≤ family 0 t ∧ family 0 t ≤ (√t+1) * family 1 t := by
  have h₀ := family_pos ht 0
  have h₁ := family_pos ht 1
  have hs : √t * family 1 t ≤ family 0 t := by
    apply le_of_sq_le_sq _ h₀.le
    rw [mul_pow,sq_sqrt ht]
    have hl := long_lower ht
    unfold long at hl
    linarith
  refine ⟨hs,le_of_mul_le_mul_right ?_ h₀⟩
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.sqrt_nonneg t) h₁.le)
  rw [← sq,mul_pow,sq_sqrt ht] at h
  have hr := radial_identity t
  unfold long at hr
  nlinarith only [h,hr,mul_nonneg ht (trans_nonneg t)]

theorem energy_decomposition (a k z : ℝ) :
    energy a k z = family 0 (arg a k z) * family 1 (arg a k z) +
      (k*a/2)^2 * trans (arg a k z) := by
  have hr := radial_identity (arg a k z)
  unfold energy
  rw [show (z*a/2)^2 = arg a k z + (k*a/2)^2 by unfold arg; ring,add_mul,← hr]
  ring

theorem high_bounds {a k z : ℝ} (ht : 0 < arg a k z) :
    let s := √(arg a k z)
    π*a^2 * (1 - 1/s) ≤ s * weight a k z ∧
    s * weight a k z ≤ π*a^2 * (1 + (k*a/2)^2 / s) := by
  let t := arg a k z
  let s := √t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have h₀ := family_pos ht.le 0
  have h₁ := family_pos ht.le 1
  have h₂ := family_pos ht.le 2
  obtain ⟨hl,hu⟩ := sector_bounds ht.le
  have hlo : family 0 t ^ 2 * (1 - 1/s) ≤ s * energy a k z := by
    have he : (s - 1) * family 0 t ≤ s^2 * family 1 t := by
      change family 0 t ≤ (s + 1) * family 1 t at hu
      nlinarith only [mul_le_mul_of_nonneg_left hu hs.le, hl]
    have hb := mul_le_mul_of_nonneg_left he h₀.le
    have hn : 0 ≤ s^2 * ((k*a/2)^2 * trans t) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (trans_nonneg t))
    rw [energy_decomposition]
    change _ ≤ s * (family 0 t * family 1 t + (k*a/2)^2 * trans t)
    field_simp
    linarith only [hb,hn]
  have hhi : s * energy a k z ≤ family 0 t ^ 2 * (1 + (k*a/2)^2 / s) := by
    have hA : s * family 1 t ≤ family 0 t := hl
    have hb : s^2 * trans t ≤ family 0 t ^ 2 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hA 2)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg h₀.le h₂.le)) (sq_nonneg _)
    have hu₁ := mul_le_mul_of_nonneg_left hA (mul_nonneg hs.le h₀.le)
    have hu₂ := mul_le_mul_of_nonneg_left hb (sq_nonneg (k*a/2))
    rw [energy_decomposition]
    change s * (family 0 t * family 1 t + (k*a/2)^2 * trans t) ≤ _
    field_simp
    linarith only [hu₁,hu₂]
  change π*a^2*(1-1/s) ≤ s * (π*a^2*energy a k z / family 0 t ^ 2) ∧
    s * (π*a^2*energy a k z / family 0 t ^ 2) ≤ π*a^2 * (1 + (k*a/2)^2 / s)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos h₀ 2), div_le_iff₀ (pow_pos h₀ 2)]
  have hp : 0 ≤ π*a^2 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hp]
  · linarith only [mul_le_mul_of_nonneg_left hhi hp]

theorem growth {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => √(arg a k z) / z) atTop (𝓝 (a/2)) := by
  have hk : Tendsto (fun z : ℝ => k/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hs : Tendsto (fun z => √((1-(k/z)^2)*a^2/4)) atTop (𝓝 (a/2)) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (hk.pow 2)).mul_const (a^2)).div_const 4
    simpa [Real.sqrt_div,Real.sqrt_sq ha.le,show √(4:ℝ) = 2 by norm_num] using h.sqrt
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [show (1-(k/z)^2)*a^2/4 = arg a k z / z^2 by unfold arg; field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hz.le]

theorem high_frequency {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => z * weight a k z) atTop (𝓝 (2 * π * a)) := by
  let s := fun z => √(arg a k z)
  have hratio : Tendsto (fun z => s z / z) atTop (𝓝 (a/2)) := growth ha k
  have hs : Tendsto s atTop atTop := by
    have h := hratio.pos_mul_atTop (half_pos ha) tendsto_id
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact div_mul_cancel₀ _ hz.ne'
  have hlim : Tendsto (fun z => s z * weight a k z) atTop (𝓝 (π*a^2)) := by
    have hp : ∀ᶠ z in atTop, 0 < arg a k z :=
      (hs.eventually (eventually_gt_atTop 0)).mono fun _ hz => Real.sqrt_pos.mp hz
    have h₁ : Tendsto (fun z => 1 / s z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
    have h₂ : Tendsto (fun z => (k*a/2)^2 / s z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (h₁.const_sub 1).const_mul (π*a^2))
      (by simpa using (h₂.const_add 1).const_mul (π*a^2))
      (hp.mono fun _ hz => (high_bounds hz).1)
      (hp.mono fun _ hz => (high_bounds hz).2)
  have h := hlim.div hratio (half_pos ha).ne'
  rw [show π*a^2/(a/2) = 2 * π * a by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.eventually (eventually_gt_atTop 0)] with z hz hsz
  rw [Pi.div_apply]
  field_simp

theorem high_negative {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => -z * weight a k z) atBot (𝓝 (2 * π * a)) := by
  have h := (high_frequency ha k).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def,weight,energy,arg,neg_sq,neg_mul,neg_div] using h

end Cavity.PipeWeight
