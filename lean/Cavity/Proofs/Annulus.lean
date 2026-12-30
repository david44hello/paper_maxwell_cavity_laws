-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Geometry

@[expose] public section

namespace Cavity.Annulus
open Real
open scoped Interval RealInnerProductSpace

/-- Cylindrical coordinates, after integration in the angle and along the axis.
The azimuthal field is r/2 and the harmonic generator is 1/r. -/
theorem integrals {a R : ℝ} (ha : 0 < a) (hr : a < R) :
    (∫ r in a..R, r) = (R^2-a^2)/2 ∧
    (∫ r in a..R, r * r^2) = (R^4-a^4)/4 ∧
    (∫ r in a..R, r * (r/2) * (1/r)) = (R^2-a^2)/4 ∧
    (∫ r in a..R, r * (1/r)^2) = Real.log (R/a) := by
  have hn (r : ℝ) (h : r ∈ Set.uIcc a R) : 0 < r := by
    rw [Set.uIcc_of_le hr.le] at h
    exact ha.trans_le h.1
  have h1 : (∫ r in a..R, r) = (R^2-a^2)/2 := by
    simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [show (fun r : ℝ => r * r^2) = (fun r => r^3) by funext r; ring]
    norm_num [integral_pow]
  · calc
      _ = ∫ r in a..R, r / 2 := by
        apply intervalIntegral.integral_congr
        intro r h
        have := hn r h
        field_simp
      _ = _ := by rw [intervalIntegral.integral_div, h1]; ring
  · rw [← integral_one_div_of_pos ha (ha.trans hr)]
    apply intervalIntegral.integral_congr
    intro r h
    have := hn r h
    field_simp

theorem deficit {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Axion.Spectrum E F) (d : Axion.HodgeData s.w)
    {a R L : ℝ} (ha : 0 < a) (hr : a < R) (hl : 0 < L)
    (v : F) (hv : v ∈ d.M) (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v)
    (hg : d.grad = 0) (volume : s.V = 2 * π * L * ∫ r in a..R, r)
    (inertia : d.Izz = 2 * π * L * ∫ r in a..R, r * r^2)
    (pairing : ⟪d.H₀, v⟫ = 2 * π * L * ∫ r in a..R, r * (r/2) * (1/r))
    (norm : ‖v‖ ^ 2 = 2 * π * L * ∫ r in a..R, r * (1/r)^2) :
    s.moment = (R^2+a^2)/(8 * s.c^2) - (R^2-a^2)/(8*s.c^2*Real.log (R/a)) ∧
    s.moment < d.Izz / (4 * s.c^2 * s.V) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := integrals ha hr
  rw [h₁] at volume
  rw [h₂] at inertia
  rw [h₃] at pairing
  rw [h₄] at norm
  have h := s.coax d ha hr hl v hv hs hg (by rw [volume]; ring)
    (by rw [inertia,volume]; ring) (by rw [pairing]; ring) norm
  exact ⟨h.1, h.2.1⟩

end Cavity.Annulus
