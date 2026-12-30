-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Monopole

@[expose] public section

/-! The contribution of one transverse magnetic frequency in the open
pipe. Below cutoff, a radial limit determines the on-axis amplitude
without assuming the Bessel formula for the trace. -/

namespace Cavity.Infinite
open Monopole Radial Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

variable {a k z j : ℝ}

theorem no_zero (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (x : ℝ) (hx : x ∈ Icc 0 a) (z : ℝ) : u (z^2-k^2) x ≠ 0 := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,(values _).1]
    exact one_ne_zero
  exact PipeWeight.regular_denominator h hk hj
    ((mul_le_mul_of_nonneg_left hx.2 hk.le).trans_lt cut) z

theorem radial_limit (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j) :
    Tendsto s.ez (𝓝[<] a) (𝓝 (s.ez 0 * u (z^2-k^2) a)) := by
  have hc : Continuous (fun x => s.ez 0 * u (z^2-k^2) x) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (cu _))
  apply (hc.continuousWithinAt (x := a) (s := Iio a)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds] with r hr hp
  exact (s.profiles hk ⟨hp,hr⟩ (fun x hx => no_zero hk hj cut x
    ⟨hx.1,hx.2.trans (le_of_lt hr)⟩ z)).1.symm

theorem slice (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    {F : ℂ} (trace : Tendsto s.ez (𝓝[<] a) (𝓝 F)) :
    sectionEnergy s = PipeWeight.weight a k z * ‖F‖^2 := by
  let d := z^2-k^2
  have eq : F = s.ez 0 * u d a := tendsto_nhds_unique trace (radial_limit s ha hk hj cut)
  have hn : u d a ≠ 0 := no_zero hk hj cut a (right_mem_Icc.mpr ha.le) z
  have h :
      (∫ r in (0:ℝ)..a, r * (‖s.ez r‖^2 + ‖s.er r‖^2)) =
       ‖s.ez 0‖^2 * ((∫ r in (0:ℝ)..a, r * u d r ^ 2) +
        z^2 * ∫ r in (0:ℝ)..a, r * v d r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add,
      ← intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr_Ioo_of_le ha.le
      intro r hr
      have hm := s.norms hk hr (fun x hx => no_zero hk hj cut x
        ⟨hx.1,hx.2.trans hr.2.le⟩ z)
      dsimp only
      rw [hm.1,hm.2.1]
      unfold d
      ring
    · exact (continuous_id.mul ((cu d).pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_id.mul ((cv d).pow 2))).intervalIntegrable _ _
  rw [sectionEnergy,h,eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,← pipe_normalization]
  unfold d at hn ⊢
  field_simp

/-- The unweighted integral is the physical TM part of the axial
Plancherel integral. The trace pairing is needed only at the selected
frequency. It is stated before solving for the on-axis voltage. -/
theorem finite_pipe {k₀ L ω ε U : ℝ} (F : ℝ → ℂ) (s : ∀ y : ℝ, Sector a k (y+k₀))
    (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hu : 0 < U)
    (boundary : ∀ᵐ y, Tendsto (s y).ez (𝓝[<] a) (𝓝 (F y)))
    (at_target : Tendsto (s 0).ez (𝓝[<] a) (𝓝 (F 0)))
    (hf : Integrable (fun y => sectionEnergy (s y)))
    (plancherel : ε / 2 * ((∫ y, sectionEnergy (s y)) / (2 * π)) ≤ U)
    (pairing : ∀ δ, 0 < δ → (∫ y, F y * (FinitePipe.window L δ y : ℂ)) =
      ((2 * π : ℝ) : ℂ) * F 0) :
    let price := FinitePipe.cost L ω ε (u (k₀^2-k^2) a) (fun y => PipeWeight.weight a k (y+k₀))
    ‖(s 0).ez 0‖ ^ 2 / (ω * U) ≤ sInf (price '' Ioi 0) ∧ sInf (price '' Ioi 0) ≤ price 1 := by
  have h : (fun y => sectionEnergy (s y)) =ᵐ[volume]
      (fun y => PipeWeight.weight a k (y+k₀) * ‖F y‖ ^ 2) :=
    boundary.mono fun y hy => slice (s y) ha hk hj cut hy
  have h0 := tendsto_nhds_unique at_target (radial_limit (s 0) ha hk hj cut)
  simp only [zero_add] at h0
  rw [integral_congr_ae h] at plancherel
  refine (PipeWeight.finite_ceiling (V := (s 0).ez 0) F ha hk hj cut hl ho he hu
    (hf.congr h) plancherel ?_).2
  intro δ hd
  rw [pairing δ hd,h0, Complex.ofReal_mul (2*π)]
  change _ = ((↑(2*π : ℝ) * ↑(u (k₀^2-k^2) a)) * (s 0).ez 0)
  ring

end
end Cavity.Infinite
