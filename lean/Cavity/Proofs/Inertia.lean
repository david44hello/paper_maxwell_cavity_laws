-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Geometry

@[expose] public section

/-! Volumes and centroidal moments in cylindrical coordinates.
For a ball, the disk at height z has squared radius R²-z². -/
namespace Cavity.Inertia
open Real

theorem circular (L R : ℝ) :
    2 * π * L * (∫ r in (0:ℝ)..R, r) = π * L * R^2 ∧
    2 * π * L * (∫ r in (0:ℝ)..R, r^3) = π * L * R^4 / 2 := by
  norm_num [integral_pow]
  constructor <;> ring

theorem sections (R : ℝ) :
    π * (∫ z in -R..R, R^2 - z^2) = 4 * π * R^3 / 3 ∧
    π/2 * (∫ z in -R..R, (R^2 - z^2)^2) = 8 * π * R^5 / 15 := by
  have h1 : Continuous (fun _ : ℝ => R^2) := continuous_const
  have h2 : Continuous (fun x : ℝ => x^2) := continuous_id.pow _
  have h3 : Continuous (fun _ : ℝ => R^4) := continuous_const
  have h4 : Continuous (fun x : ℝ => 2*R^2*x^2) := continuous_const.mul h2
  have h5 : Continuous (fun x : ℝ => x^4) := continuous_id.pow _
  constructor
  · rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
    ring
  · rw [show (fun z : ℝ => (R^2 - z^2)^2) = (fun z => R^4 - 2*R^2*z^2 + z^4) by
      funext z; ring]
    have hd : Continuous (fun z : ℝ => R^4 - 2*R^2*z^2) := h3.sub h4
    rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (h5.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h3.intervalIntegrable _ _) (h4.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
    ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (s : Axion.Spectrum E F) (d : Axion.HodgeData s.w)

theorem cylinder {L R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = 2 * π * L * ∫ r in (0:ℝ)..R, r)
    (moment : d.Izz = 2 * π * L * ∫ r in (0:ℝ)..R, r^3) :
    s.moment = R^2/(8*s.c^2) := by
  apply s.cylinder d hg hm
  rw [vol,moment,(circular L R).1,(circular L R).2]
  ring

theorem sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = π * (∫ z in -R..R, R^2 - z^2))
    (moment : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2)) :
    s.moment = R^2/(10*s.c^2) := by
  apply s.sphere d hg hm
  rw [vol,moment,(sections R).1,(sections R).2]
  ring

theorem concentric_shell {a R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (volume : s.V = π * (∫ z in -R..R, R^2 - z^2) - π * (∫ z in -a..a, a^2 - z^2))
    (inertia : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2) -
      π/2 * (∫ z in -a..a, (a^2 - z^2)^2)) :
    s.moment = (R^5-a^5)/(10*s.c^2*(R^3-a^3)) := by
  rw [(sections R).1, (sections a).1] at volume
  rw [(sections R).2, (sections a).2] at inertia
  have hd : 0 < R^3 - a^3 := by
    apply pos_of_mul_pos_right _ Real.pi_pos.le
    linarith [s.V_pos]
  rw [s.no_deficit d hg hm, inertia, div_eq_div_iff
    (by have := s.c_pos; have := s.V_pos; positivity)
    (by have := s.c_pos; positivity), volume]
  ring

end Cavity.Inertia
