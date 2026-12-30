-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Series

@[expose] public section

/-! Existence and simplicity of the first positive zero used in the disk example. -/
open Set Filter
open scoped Topology
namespace Cavity.Series

theorem negative_at_eight : first (-1) (Real.sqrt 8) < 0 := by
  let f : ℕ → ℝ := fun n => term 0 (n+1) 2
  have decr : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [f, term, Nat.add_zero, Nat.factorial_succ (n+1), pow_succ _ (n+1)]
    push_cast
    have hf : 0 < (((n+1).factorial) : ℝ) := by positivity
    field_simp
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hs : HasSum (fun n => term 0 (n+1) (-2)) (family 0 (-2) - 1) := by
    have h := split 0 (-2)
    norm_num at h
    rw [show family 0 (-2) - 1 = ∑' n, term 0 (n+1) (-2) by linarith]
    exact ((converges 0 (-2)).comp_injective Nat.succ_injective).hasSum
  have he : (fun n => (-1:ℝ)^n * f n) = fun n => -term 0 (n+1) (-2) := by
    funext n
    unfold f term
    rw [show (-2:ℝ) = (-1) * 2 by norm_num, mul_pow, pow_succ (-1:ℝ)]
    ring
  have ht : HasSum (fun n => (-1:ℝ)^n * f n) (-(family 0 (-2) - 1)) := by
    rw [he]
    exact hs.neg
  have h := decr.alternating_series_le_tendsto ht.tendsto_sum_nat 2
  norm_num [Finset.sum_range_succ, f, term, Nat.factorial] at h
  unfold first
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8), show (-1:ℝ) * 8 / 4 = -2 by norm_num]
  linarith

theorem first_root : ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j := by
  have hc := ordinary.continuous₀
  have hz := ordinary.zero₀
  let Z := Icc (0:ℝ) (Real.sqrt 8) ∩ (first (-1)) ⁻¹' {0}
  have hcompact : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hex : Z.Nonempty := by
    have he : 0 ∈ Icc (first (-1) (Real.sqrt 8)) (first (-1) 0) :=
      ⟨negative_at_eight.le, by rw [hz]; norm_num⟩
    obtain ⟨x,hx,heq⟩ := intermediate_value_Icc' (Real.sqrt_nonneg 8) hc.continuousOn he
    exact ⟨x,hx,heq⟩
  obtain ⟨j, ⟨⟨hp,hb⟩, hj⟩, hmin⟩ := hcompact.exists_isLeast hex
  change first (-1) j = 0 at hj
  have hpos : 0 < j := hp.lt_of_ne fun eq => by rw [← eq, hz] at hj; norm_num at hj
  refine ⟨j, ⟨hpos,hj⟩, ?_⟩
  rintro x ⟨hx,he⟩
  rcases le_total x (Real.sqrt 8) with h | h
  · exact hmin ⟨⟨hx.le,h⟩,he⟩
  · exact hb.trans h

theorem simple {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) :
    second (-1) j ≠ 0 := by
  let f := fun x : ℝ => x^2 / 2 * (first (-1) x ^ 2 + second (-1) x ^ 2)
  have eq (x : ℝ) : HasDerivAt f (x * first (-1) x ^ 2) x := ordinary.second_deriv x
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (eq x).continuousAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
    · exact fun x _ => (eq x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(eq x).deriv]
      exact mul_nonneg (interior_subset hx) (sq_nonneg _)
  have h1 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < first (-1) x :=
    ((ordinary.continuous₀.continuousAt (x := 0)).eventually
      (lt_mem_nhds (show 0 < first (-1) 0 by rw [ordinary.zero₀]; norm_num))).filter_mono
        nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x < j :=
    (eventually_lt_nhds hj).filter_mono nhdsWithin_le_nhds
  have h0 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx1,hx2⟩ := (h0.and (h1.and h2)).exists
  change 0 < x at hx
  have hxpos : 0 < f x := by unfold f; positivity
  have hp : 0 < f j := hxpos.trans_le (hm (mem_Ici.mpr hx.le) (mem_Ici.mpr hj.le) hx2.le)
  intro hh
  simp [f,hz,hh] at hp

theorem disk_benchmark :
    ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j ∧
      Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 := by
  obtain ⟨j,hj⟩ := first_root
  exact ⟨j,hj,disk hj.1.1 hj.1.2 (simple hj.1.1 hj.1.2)⟩

end Cavity.Series
