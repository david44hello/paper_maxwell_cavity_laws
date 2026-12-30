-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.FinitePipe
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section

/-! A trapezoidal window as a moving average of a rectangular pulse.
The Fourier variable in the paper is angular frequency. -/
namespace Cavity.Window
open MeasureTheory Set Real
open scoped Convolution FourierTransform
noncomputable section

theorem integrable_box (d : ℝ) : Integrable (box d) := by
  exact (integrableOn_const (by simp : volume (Icc (-(d/2)) (d/2)) ≠ ⊤)).integrable_indicator
    measurableSet_Icc

theorem flat {L δ x : ℝ} (hd : 0 < δ) (hx : |x| ≤ L/2) : ramp L δ x = 1 := by
  have eq (t : ℝ) : box δ t * box (L+δ) (x-t) = box δ t := by
    by_cases ht : t ∈ Icc (-(δ/2)) (δ/2)
    · have h : x-t ∈ Icc (-((L+δ)/2)) ((L+δ)/2) := by
        constructor <;> linarith [ht.1, ht.2, (abs_le.mp hx).1, (abs_le.mp hx).2]
      rw [show box (L+δ) (x-t) = 1 from indicator_of_mem h _, mul_one]
    · rw [show box δ t = 0 from indicator_of_notMem ht _, zero_mul]
  rw [ramp,convolution_mul]
  simp_rw [eq]
  have h : (∫ t, box δ t) = (δ:ℂ) := by
    rw [box,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le
      (by linarith),show δ/2 - -(δ/2) = δ by ring]
    simp [Complex.real_smul]
  rw [h,div_self (by exact_mod_cast hd.ne')]

theorem support {L δ x : ℝ} (hx : L/2 + δ < |x|) : ramp L δ x = 0 := by
  have eq (t : ℝ) : box δ t * box (L+δ) (x-t) = 0 := by
    by_cases ht : t ∈ Icc (-(δ/2)) (δ/2)
    · have h : x-t ∉ Icc (-((L+δ)/2)) ((L+δ)/2) := by
        intro hz
        apply hx.not_ge
        rw [abs_le]
        constructor <;> linarith [ht.1,ht.2,hz.1,hz.2]
      rw [show box (L+δ) (x-t) = 0 from indicator_of_notMem h _, mul_zero]
    · rw [show box δ t = 0 from indicator_of_notMem ht _, zero_mul]
  simp only [ramp,convolution_mul,eq,integral_zero,zero_div]

theorem transform_box {d : ℝ} (hd : 0 < d) (y : ℝ) :
    𝓕 (box d) (-y/(2*π)) = ((d * sinc (d*y/2) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have eq (t : ℝ) : -2 * π * t * (-y/(2*π)) = t*y := by field_simp
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hb (t : ℝ) : Complex.exp (↑(t*y) * Complex.I) * box d t =
      (Icc (-(d/2)) (d/2)).indicator (fun t => Complex.exp (↑(t*y) * Complex.I)) t := by
    by_cases h : t ∈ Icc (-(d/2)) (d/2) <;> simp [box,h]
  simp_rw [eq, smul_eq_mul, hb]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(d/2) ≤ d/2)]
  by_cases hy : y = 0
  · simp [hy,intervalIntegral.integral_const,Complex.real_smul]
  rw [intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Complex.exp ((t:ℂ) * Complex.I)) hy,neg_mul,
    integral_exp_mul_I_eq_sinc,Complex.real_smul,div_mul_eq_mul_div]
  push_cast
  field_simp

theorem transform {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    𝓕 (ramp L δ) (-y/(2*π)) = (FinitePipe.window L δ y : ℂ) := by
  let f := box δ ⋆[ContinuousLinearMap.mul ℂ ℂ] box (L+δ)
  have eq : 𝓕 (ramp L δ) (-y/(2*π)) = 𝓕 f (-y/(2*π)) / δ := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
      ← integral_div]
    simp only [ramp,f,smul_eq_mul,mul_div_assoc]
  rw [eq]
  unfold f
  rw [Real.fourier_mul_convolution_eq (integrable_box _)
    (integrable_box _),transform_box hd,transform_box (add_pos hl hd),FinitePipe.window]
  push_cast
  field_simp

theorem formula (L δ x : ℝ) : ramp L δ x = ↑(overlap L δ x) / (δ:ℂ) := by
  let a := max (-(δ/2)) (x - (L+δ)/2)
  let b := min (δ/2) (x + (L+δ)/2)
  have eq (t : ℝ) : box δ t * box (L+δ) (x-t) = (Icc a b).indicator (fun _ => (1:ℂ)) t := by
    have hm : t ∈ Icc a b ↔ t ∈ Icc (-(δ/2)) (δ/2) ∧ x-t ∈ Icc (-((L+δ)/2)) ((L+δ)/2) := by
      simp only [mem_Icc,a,b,max_le_iff,le_min_iff]
      constructor
      · rintro ⟨⟨hp,hq⟩,hr,hs⟩
        exact ⟨⟨hp,hr⟩,by linarith,by linarith⟩
      · rintro ⟨⟨hp,hq⟩,hr,hs⟩
        exact ⟨⟨hp,by linarith⟩,hq,by linarith⟩
    simp only [box,Set.indicator,hm]
    split_ifs <;> simp_all
  rw [ramp,convolution_mul]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    Complex.real_smul,mul_one]
  rfl

theorem lipschitz (L δ : ℝ) : ∃ K, LipschitzWith K (ramp L δ) := by
  have hlo := ((LipschitzWith.id (α := ℝ)).sub (LipschitzWith.const ((L+δ)/2))).const_max (-(δ/2))
  have hhi := ((LipschitzWith.id (α := ℝ)).add (LipschitzWith.const ((L+δ)/2))).const_min (δ/2)
  have h := Complex.isometry_ofReal.lipschitzWith.comp ((hhi.sub hlo).max_const 0)
  have m := (ContinuousLinearMap.mul ℂ ℂ (δ:ℂ)⁻¹).lipschitzWith.comp h
  rw [show ramp L δ = (fun x => (δ:ℂ)⁻¹ * ↑(overlap L δ x)) by
    funext x; rw [formula,div_eq_mul_inv,mul_comm]]
  exact ⟨_,m⟩

theorem compact (L δ : ℝ) : HasCompactSupport (ramp L δ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(L/2+δ)) (b := L/2+δ)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun ht => hx (support ht))

/-- T is the compactly supported axial trace functional at the target
frequency. Its support property is needed on Lipschitz tests vanishing
on the closed iris interval. Fourier duality is an analytic input. -/
theorem pairing {L : ℝ} (hl : 0 < L) (F : ℝ → ℂ) (T : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    (total : T 1 = F 0)
    (vanish : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → (∀ x, |x| ≤ L/2 → g x = 0) → T g = 0)
    (duality : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → HasCompactSupport g →
      (∫ y, F y * 𝓕 g (-y/(2*π))) = ((2 * π : ℝ) : ℂ) * T g) (δ : ℝ) (hd : 0 < δ) :
    (∫ y, F y * (FinitePipe.window L δ y : ℂ)) = ((2 * π : ℝ) : ℂ) * F 0 := by
  have hz : T (ramp L δ - 1) = 0 := by
    apply vanish
    · obtain ⟨K,hK⟩ := lipschitz L δ
      exact ⟨_,hK.sub (LipschitzWith.const (1:ℂ))⟩
    · intro x hx
      simp [flat hd hx]
  rw [map_sub,total,sub_eq_zero] at hz
  simp_rw [← transform hl hd,duality _ (lipschitz L δ) (compact L δ),hz]

end
end Cavity.Window
