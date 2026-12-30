-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity

theorem balance (m : Cell) :
    m.electric.total = m.magnetic.total :=
  (mul_left_cancel₀ m.positive.ne' m.green).symm

theorem energy_eq (m : Cell) : m.energy = 2 * m.electric.total := by
  unfold Cell.energy
  rw [← balance, two_mul]

theorem bore_le_total (p : Spectrum) : p.bore ≤ p.total :=
  le_add_of_nonneg_right p.exterior_nonneg

theorem subset_energy (p : Spectrum) (s : Set Index) :
    (∑' i : s, p.mode i) ≤ p.bore :=
  (p.parseval.summable.tsum_subtype_le p.mode s p.nonneg).trans_eq p.parseval.tsum_eq

theorem partner_negates (i : Index) (anti : Bool) (period : ℝ) :
    axial (if anti then Real.pi else 0) period (partner anti i) =
      - axial (if anti then Real.pi else 0) period i := by
  cases anti <;> simp [axial, partner] <;> ring

theorem pair_distinct (i : Index) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0) :
    i ≠ partner anti i := by
  intro heq
  have h := partner_negates i anti period
  rw [← heq] at h
  exact hk (by linarith)

theorem pair_energy (p : Spectrum) (i j : Index) (hne : i ≠ j)
    (heq : p.mode j = p.mode i) : 2 * p.mode i ≤ p.bore := by
  have h := sum_le_hasSum ({i,j} : Finset Index) (fun k _ => p.nonneg k) p.parseval
  simpa [hne, heq, two_mul] using h

theorem harmonic_bound (p : Spectrum) (i : Index) : p.mode i ≤ p.bore := by
  simpa using sum_le_hasSum ({i} : Finset Index) (fun k _ => p.nonneg k) p.parseval

theorem projected (m : Cell) (s : Set Index) :
    m.energy = 2 * max m.electric.total m.magnetic.total ∧
    2 * max m.electric.bore m.magnetic.bore ≤ m.energy ∧
    2 * max (∑' i : s, m.electric.mode i) (∑' i : s, m.magnetic.mode i) ≤
      2 * max m.electric.bore m.magnetic.bore := by
  have h : m.energy = 2 * max m.electric.total m.magnetic.total := by
    rw [energy_eq, ← balance, max_self]
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    exact mul_le_mul_of_nonneg_left (max_le_max (bore_le_total _) (bore_le_total _)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (max_le_max (subset_energy _ s) (subset_energy _ s)) (by norm_num)

theorem doubled (m : Cell) (i : Index) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0)
    (he : m.electric.mode (partner anti i) = m.electric.mode i)
    (hh : m.magnetic.mode (partner anti i) = m.magnetic.mode i) :
    4 * max (m.electric.mode i) (m.magnetic.mode i) ≤ m.energy := by
  have hn := pair_distinct i anti period hk
  have he' := (pair_energy _ _ _ hn he).trans (bore_le_total m.electric)
  have hh' := (pair_energy _ _ _ hn hh).trans (bore_le_total m.magnetic)
  rw [energy_eq, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  exact max_le (by linarith) (by linarith [balance m])

/-- A nonzero pair, witnessing consistency of these energy hypotheses only. -/
noncomputable def pairedSpectrum : Spectrum where
  mode i := (if i = (0, 1) then 1 else 0) + (if i = (0, -1) then 1 else 0)
  nonneg i := by split_ifs <;> norm_num
  bore := 2
  parseval := by
    have h (i : Index) : HasSum (fun j => if j = i then (1:ℝ) else 0) 1 := by
      exact hasSum_ite_eq i (1:ℝ)
    convert (h (0,1)).add (h (0,-1)) using 1
    norm_num
  exterior := 1
  exterior_nonneg := by norm_num

noncomputable def pairedCell : Cell := ⟨pairedSpectrum, pairedSpectrum, 1, by norm_num, rfl⟩

theorem paired_example :
    pairedCell.energy = 6 ∧ pairedCell.electric.mode (0,1) = 1 ∧
    pairedCell.electric.mode (partner false (0,1)) = 1 ∧
    pairedCell.magnetic.mode (partner false (0,1)) = 1 ∧ axial 0 1 (0,1) ≠ 0 := by
  norm_num [Cell.energy, Spectrum.total, pairedCell, pairedSpectrum, partner, axial, Real.pi_ne_zero]

end Cavity
