-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Axion

@[expose] public section

open Real
open scoped RealInnerProductSpace
namespace Cavity.Axion.Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (s : Spectrum E F) (d : HodgeData s.w)

/-- A trivial magnetic harmonic subspace removes the topological term.
Rotational symmetry enters via the homogeneous Neumann solution. -/
theorem no_deficit (hg : d.grad = 0) (hm : d.M = ⊥) :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) := by
  have h := d.harm_mem
  rw [hm, Submodule.mem_bot] at h
  exact (s.moment_eq_ceiling_iff d).mpr ⟨hg,h⟩

theorem cylinder {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = s.V * R^2 / 2) :
    s.moment = R^2 / (8 * s.c ^ 2) := by
  rw [s.no_deficit d hg hm, inertia]
  field_simp [s.c_pos.ne', s.V_pos.ne']
  ring

theorem sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = 2 * s.V * R^2 / 5) :
    s.moment = R^2 / (10 * s.c ^ 2) := by
  rw [s.no_deficit d hg hm, inertia]
  field_simp [s.c_pos.ne', s.V_pos.ne']
  ring

theorem prism {L area torsion : ℝ} (hl : 0 < L) (ha : 0 < area)
    (volume : s.V = L * area) (hm : d.M = ⊥)
    (warping : ‖d.H₀ - d.grad‖ ^ 2 = L * torsion / 4) :
    s.moment = torsion / (4 * s.c ^ 2 * area) := by
  have h := d.harm_mem
  rw [hm, Submodule.mem_bot] at h
  rw [d.decomp, h, add_zero, add_sub_cancel_right] at warping
  rw [s.moment_eq, warping, volume]
  field_simp [s.c_pos.ne']

/-- In a one-dimensional harmonic space, the energy removed by projection
is the squared pairing divided by the squared norm of any generator. -/
theorem projection_formula (v : F) (hv : v ∈ d.M)
    (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v) (hn : v ≠ 0) :
    ‖d.harm‖ ^ 2 = ⟪d.H₀, v⟫ ^ 2 / ‖v‖ ^ 2 := by
  obtain ⟨t, ht⟩ := hs _ d.harm_mem
  rw [d.harmonic_pairing v hv, ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hp := norm_pos_iff.mpr hn
  field_simp

theorem coax {a R L : ℝ} (ha : 0 < a) (hr : a < R) (hl : 0 < L)
    (v : F) (hv : v ∈ d.M) (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v)
    (hg : d.grad = 0) (volume : s.V = π * L * (R^2 - a^2))
    (inertia : d.Izz = s.V * (R^2 + a^2) / 2)
    (pairing : ⟪d.H₀, v⟫ = π * L * (R^2 - a^2) / 2)
    (norm : ‖v‖ ^ 2 = 2 * π * L * Real.log (R/a)) :
    s.moment = (R^2 + a^2) / (8 * s.c^2) -
      (R^2 - a^2) / (8 * s.c^2 * Real.log (R/a)) ∧
    s.moment < d.Izz / (4 * s.c^2 * s.V) ∧
    d.Izz / (4 * s.c^2 * s.V) = (R^2 + a^2) / (8 * s.c^2) := by
  have hlog := Real.log_pos ((one_lt_div ha).mpr hr)
  have hdiff : 0 < R^2 - a^2 := by nlinarith
  have hn : v ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at norm
    exact absurd norm.symm (by positivity : 2 * π * L * Real.log (R/a) ≠ 0)
  have hc := s.c_pos
  have ht : d.Izz / (4 * s.c^2 * s.V) = (R^2 + a^2) / (8 * s.c^2) := by
    rw [inertia]
    field_simp [s.V_pos.ne']
    ring
  have loss : ‖d.harm‖ ^ 2 / (s.c^2 * s.V) =
      (R^2 - a^2) / (8 * s.c^2 * Real.log (R/a)) := by
    rw [s.projection_formula d v hv hs hn, norm, pairing, volume]
    field_simp
    ring
  rw [s.moment_deficit d, hg, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    sub_zero, loss, ht]
  exact ⟨rfl, sub_lt_self _ (by positivity), rfl⟩

end Cavity.Axion.Spectrum
