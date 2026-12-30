-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Acceleration
public import Cavity.Proofs.Bessel
public import Cavity.Proofs.Dipole

@[expose] public section

open Filter Real
open scoped Topology
namespace Cavity
noncomputable section

theorem physical_light_line (p : Bessel.Pair) (s : p.Taylor) (ka : ℝ) :
    Tendsto (fun β => p.phiE ka (argument ka β)) (𝓝[<] 1) (𝓝 (1 + ka ^ 2 / 8)) ∧
    Tendsto (fun β => p.phiH ka (argument ka β)) (𝓝[<] 1) (𝓝 (ka ^ 2 / 8)) ∧
    Tendsto (fun β => p.phiE ka (argument ka β) - p.phiH ka (argument ka β))
      (𝓝[<] 1) (𝓝 1) := by
  have hc : ContinuousAt (argument ka) 1 := by
    unfold argument
    fun_prop (disch := norm_num)
  have h : Tendsto (argument ka) (𝓝[<] 1) (𝓝 0) := by
    simpa [argument] using (hc.continuousWithinAt (s := Set.Iio 1)).tendsto
  have he := (p.continuousAt_phiE s ka).tendsto.comp h
  have hh := (p.continuousAt_phiH s ka).tendsto.comp h
  have hd := he.sub hh
  rw [p.phi_sub_zero] at hd
  rw [p.phiE_zero] at he
  rw [p.phiH_zero] at hh
  exact ⟨he, hh, hd⟩

theorem physical_arguments {ka β : ℝ} (hk : 0 < ka) (hb : 0 < β) (hl : β < 1) :
    0 < argument ka β ∧
    (1 / √(1 - β^2))^2 - β^2 * (1 / √(1 - β^2))^2 = 1 ∧
    β^2 * (1 / √(1 - β^2))^2 = (ka / argument ka β)^2 := by
  have ht : 0 < 1 - β^2 := by nlinarith
  have hs := Real.sq_sqrt ht.le
  have hp := Real.sqrt_pos.2 ht
  unfold argument
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp

theorem accelerated {m : Cell} (a : Acceleration m) (p : Bessel.Pair)
    (β : ℝ) (hphi : a.phiE = p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) ∧
    a.impedance / a.length ≤ wave a.standing * (a.eta * a.k) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) := by
  rw [← hphi]
  exact ⟨a.bound, a.length_bound⟩

theorem light_speed {m : Cell} (a : Acceleration m)
    (hphi : a.phiE = 1 + (a.k * a.radius)^2 / 8) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius)^2 * (1 + (a.k * a.radius)^2 / 8)) := by
  rw [← hphi]
  exact a.bound

theorem equal_split (u v : ℂ) :
    u + v = 0 ↔ u = (u-v) / 2 ∧ -v = (u-v) / 2 := by
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h]
    constructor <;> ring
  · rintro ⟨h, h'⟩
    rw [← h] at h'
    rw [← h', neg_add_cancel]

theorem pure_penalty (x : ℝ) : 0 < Dipole.poly x 12 / Dipole.poly x 48 ∧
    Dipole.poly x 12 / Dipole.poly x 48 < 1 := by
  unfold Dipole.poly
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem subwavelength :
    Tendsto (fun x => Dipole.poly x 48 / Dipole.poly x 12) (𝓝[>] 0) (𝓝 4) := by
  have hc : ContinuousAt (fun x => Dipole.poly x 48 / Dipole.poly x 12) 0 := by
    unfold Dipole.poly
    fun_prop (disch := norm_num)
  have h := (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  norm_num [Dipole.poly] at h
  exact h

theorem penalty_at_example :
    3.665 < Dipole.poly 0.352 48 / Dipole.poly 0.352 12 ∧
    Dipole.poly 0.352 48 / Dipole.poly 0.352 12 < 3.675 := by
  norm_num [Dipole.poly]

end
end Cavity
