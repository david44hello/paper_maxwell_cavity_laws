-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Graded

@[expose] public section

/-! An elementary spherical TE example. In units with core radius one,
take wavenumbers 2π and π in the two layers. The impedance improvement
uses the radial identity, independently of a numerical root finder. -/

open Real Set Filter
open scoped Topology
namespace Cavity.CoreSphere
noncomputable section

theorem profile_deriv {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (profile k) (slope k r) r := by
  have h := (hasDerivAt_id' r).const_mul k
  have hp := ((h.sin.div h (mul_pos hk hr).ne').sub h.cos)
  have he : profile k =ᶠ[𝓝 r] fun x => sin (k*x)/(k*x) - cos (k*x) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    simp [profile, sinc_of_ne_zero (mul_pos hk hx).ne']
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hp using 1
  unfold slope
  field_simp
  ring

theorem radial_equation {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (slope k) (-(k^2 - 2 / r^2) * profile k r) r := by
  have h := (hasDerivAt_id' r).const_mul k
  have hc := h.cos.div (hasDerivAt_id' r) hr.ne'
  have hs := h.sin.div (((hasDerivAt_id' r).pow 2).const_mul k) (by dsimp; positivity)
  have hd := (hc.sub hs).add (h.sin.const_mul k)
  convert hd using 1
  · funext s
    rfl
  unfold profile
  rw [sinc_of_ne_zero (mul_pos hk hr).ne']
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem regular_center (k : ℝ) : profile k 0 = 0 ∧
    Tendsto (profile k) (𝓝 0) (𝓝 0) := by
  have hz : profile k 0 = 0 := by simp [profile]
  have hc : Continuous (profile k) :=
    (continuous_sinc.comp (continuous_const.mul continuous_id)).sub
      (continuous_cos.comp (continuous_const.mul continuous_id))
  exact ⟨hz, by simpa only [hz] using hc.tendsto 0⟩

theorem matching :
    -profile (2*π) 1 = 1 ∧ profile π 1 = 1 ∧
    -slope (2*π) 1 = slope π 1 := by
  have hp := pi_pos
  simp [profile, slope, sinc_of_ne_zero hp.ne', sinc_of_ne_zero (show 2*π ≠ 0 by positivity),
    sin_two_pi, cos_two_pi]

theorem outer_zero : ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 := by
  have h1 := matching.2.1
  have h2 : profile π 2 = -1 := by
    rw [profile, mul_comm π, sinc_of_ne_zero (by positivity), sin_two_pi, cos_two_pi]
    norm_num
  have hc : Continuous (profile π) :=
    (continuous_sinc.comp (continuous_const.mul continuous_id)).sub
      (continuous_cos.comp (continuous_const.mul continuous_id))
  obtain ⟨R, ⟨hl,hr⟩, h⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (profile π 2) (profile π 1) by
      rw [h1,h2]; constructor <;> norm_num)
  refine ⟨R, lt_of_le_of_ne hl ?_, lt_of_le_of_ne hr ?_, h⟩
  · intro he
    rw [← he, h1] at h
    norm_num at h
  · intro he
    rw [he, h2] at h
    norm_num at h

/-- For a TE field Eφ = u(r) sin θ / r the interface trace at r=1
is sin θ. Its sphere integral uses the area density sin θ. -/
theorem trace_integral :
    (2 * π) * (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ) = 8 * π / 3 := by
  rw [matching.2.1]
  have hd (x : ℝ) : HasDerivAt (fun t => cos t ^ 3 / 3 - cos t)
      ((1 * sin x) ^ 2 * sin x) x := by
    convert (((hasDerivAt_cos x).pow 3).div_const 3).sub (hasDerivAt_cos x) using 1
    linear_combination sin x * (sin_sq_add_cos_sq x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [cos_pi, cos_zero]
  ring

/-- The radial TE reduction is separate from the one-dimensional matching
calculation. With εᵢ = 4 and εₒ = 1, the weighted jump is exactly 8π. -/
theorem exceeds {R η U M : ℝ} (hη : 0 < η) (hm : 0 < M)
    (radial : R * M + (4 - 1) * ((2 * π) *
      (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ)) = 4 * U) :
    η * π * R / 2 < 2 * η * π * U / M := by
  rw [trace_integral] at radial
  have h : R * M < 4 * U := by linarith [pi_pos]
  rw [lt_div_iff₀ hm]
  nlinarith only [mul_lt_mul_of_pos_left h (mul_pos hη pi_pos)]

/-- The radius is chosen by the outer PEC equation, independently of the
choice of the physical constants in the radial energy identity. -/
theorem matched_radius :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      -profile (2*π) 1 = profile π 1 ∧ -slope (2*π) 1 = slope π 1 ∧
      ∀ η U M : ℝ, 0 < η → 0 < M → R * M + 8 * π = 4 * U →
        0 < U ∧ η * π * R / 2 < 2 * η * π * U / M := by
  obtain ⟨R,hl,hr,hz⟩ := outer_zero
  refine ⟨R,hl,hr,hz,matching.1.trans matching.2.1.symm,matching.2.2,?_⟩
  intro η U M he hm h
  have hp : 0 < R := lt_trans zero_lt_one hl
  refine ⟨by linarith [mul_pos hp hm, pi_pos], exceeds he hm ?_⟩
  rw [trace_integral]
  linarith

end
end Cavity.CoreSphere
