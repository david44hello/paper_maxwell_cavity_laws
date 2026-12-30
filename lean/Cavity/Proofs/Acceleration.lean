-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Projection

@[expose] public section

namespace Cavity

theorem wave_pos (standing : Bool) : 0 < wave standing := by
  cases standing <;> norm_num [wave]

theorem energy_budget (m : Cell) (i : Index) (standing : Bool)
    (hp : standing = true → HasPartner m.electric i) :
    4 * m.electric.mode i + 2 * wave standing * m.electric.exterior ≤
      wave standing * m.energy := by
  rw [energy_eq]
  unfold Spectrum.total
  cases standing
  · norm_num [wave]
    linarith [harmonic_bound m.electric i]
  · obtain ⟨j, hn, hj⟩ := hp rfl
    norm_num [wave]
    linarith [pair_energy m.electric i j hn hj]

theorem exterior_balance (m : Cell) :
    m.magnetic.exterior - m.electric.exterior = m.electric.bore - m.magnetic.bore := by
  have h := balance m
  unfold Spectrum.total at h
  linarith

/-- Both polarizations are included. -/
theorem dual_difference (area eps mu ampE ampH phiE phiH : ℝ) :
    area / 4 * (eps * ampE * phiE + mu * ampH * phiH) -
    area / 4 * (eps * ampE * phiH + mu * ampH * phiE) =
    area / 4 * (eps * ampE - mu * ampH) * (phiE - phiH) := by ring

theorem capacitive (area eps : ℝ) (amp : ℂ) (phiE phiH : ℝ)
    (ha : 0 < area) (he : 0 < eps) (hv : amp ≠ 0) (hd : phiH < phiE) :
    0 < area / 4 * eps * ‖amp‖ ^ 2 * phiE - area / 4 * eps * ‖amp‖ ^ 2 * phiH := by
  rw [← mul_sub]
  have := sub_pos.mpr hd
  have := norm_pos_iff.mpr hv
  positivity

namespace Acceleration

variable {m : Cell} (a : Acceleration m)

theorem ratio : a.ceiling false = 2 * a.ceiling true := by
  simp only [ceiling, wave, Bool.false_eq_true, ↓reduceIte]
  ring

theorem budget :
    a.eps * Real.pi * a.radius ^ 2 * a.length * ‖a.amplitude‖ ^ 2 * a.phiE +
      2 * wave a.standing * m.electric.exterior ≤ wave a.standing * m.energy := by
  have h := energy_budget m _ a.standing a.paired
  rw [a.monopole] at h
  linarith [a.te_nonneg]

theorem cross :
    a.ceiling a.standing - a.impedance =
      (a.eta * a.length / (Real.pi * a.k * a.radius ^ 2 * a.phiE * m.energy)) *
      (wave a.standing * m.energy -
       a.eps * Real.pi * a.radius ^ 2 * a.length * ‖a.amplitude‖ ^ 2 * a.phiE) := by
  have hk := a.k_pos
  have hr := a.radius_pos
  have hp := a.phiE_pos
  have hu := a.energy_pos
  have ho := m.positive
  unfold ceiling impedance voltage
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.length_pos]
  field_simp
  ring_nf
  grind [vacuum]

theorem slack_pos :
    0 < a.eta * a.length / (Real.pi * a.k * a.radius ^ 2 * a.phiE * m.energy) := by
  have := a.eta_pos
  have := a.length_pos
  have := a.k_pos
  have := a.radius_pos
  have := a.phiE_pos
  have := a.energy_pos
  positivity

theorem bound : a.impedance ≤ a.ceiling a.standing := by
  apply sub_nonneg.mp
  rw [a.cross]
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (wave_pos a.standing).le)
    m.electric.exterior_nonneg
  exact mul_nonneg a.slack_pos.le (by linarith [a.budget])

theorem length_bound : a.impedance / a.length ≤
    wave a.standing * (a.eta * a.k) / (Real.pi * (a.k * a.radius) ^ 2 * a.phiE) := by
  refine (div_le_div_of_nonneg_right a.bound a.length_pos.le).trans_eq ?_
  unfold ceiling
  rw [div_right_comm, ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ a.length_pos.ne', mul_assoc]

theorem strict (hv : a.voltage ≠ 0)
    (continuation : m.electric.exterior = 0 → a.voltage = 0) :
    a.impedance < a.ceiling a.standing := by
  have hpos := lt_of_le_of_ne m.electric.exterior_nonneg
    (Ne.symm (mt continuation hv))
  apply sub_pos.mp
  rw [a.cross]
  apply mul_pos a.slack_pos
  have hs := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (wave_pos a.standing)) hpos
  linarith [a.budget]

end Acceleration
end Cavity
