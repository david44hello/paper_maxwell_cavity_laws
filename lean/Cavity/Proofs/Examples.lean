-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Monopole

@[expose] public section

/-! Nonzero examples for the cylindrical equations and Fourier reductions.
The radius and wavenumber are one, the period is 2π and the Bloch phase
is zero. The construction checks the bore, without imposing a wall. -/
namespace Cavity.Examples
open MeasureTheory UnitAddTorus Set Torus Cylinder Classification
open scoped ComplexConjugate
noncomputable section

abbrev ρ := Cylinder.radial 1 (2 * Real.pi) 1

theorem finite_measure : IsFiniteMeasure ρ := by
  let g := fun r : ℝ => 1 * Real.pi * (2 * Real.pi) / 2 * r
  have hc : Continuous g := continuous_const.mul continuous_id
  have hi : Integrable g (volume.restrict (Ioo 0 1)) :=
    (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := 0) (b := 1))).mono_set
      Ioo_subset_Icc_self
  apply isFiniteMeasure_withDensity
  refine (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable ?_).mpr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have := hr.1
  change 0 ≤ g r
  unfold g
  positivity

theorem finite_of_continuous (f : Field)
    (hc : ∀ j, Continuous (fun x : ℝ × Plane => f x.1 j x.2)) :
    Torus.finite ρ f := by
  let _ := finite_measure
  intro j
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := Plane))).exists_bound_of_continuousOn
    ((hc j).continuousOn (s := Icc 0 1 ×ˢ univ))
  apply MemLp.of_bound (hc j).aestronglyMeasurable M
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := average)).ae
    (inside 1 (2 * Real.pi) 1)] with p hp
  exact hM p ⟨Ioo_subset_Icc_self hp,mem_univ _⟩

def tone (i : Index) : C(Plane, ℂ) := mFourier ((finTwoArrowEquiv ℤ).symm i)

theorem single (i j : Index) (b : ℂ) :
    coeff 0 i (fun x => b * tone j x) = b * (if i = j then 1 else 0) := by
  have ho := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))
    ((finTwoArrowEquiv ℤ).symm i) ((finTwoArrowEquiv ℤ).symm j)
  simp only [mFourierLp,ContinuousMap.inner_toLp, Equiv.apply_eq_iff_eq] at ho
  rw [← ho,← integral_const_mul]
  unfold coeff mFourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,twist,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero, one_mul,tone,mFourier_neg]
  ring

def sector (A : ℂ) : Monopole.Sector 1 1 (1/1) where
  ez := fun _ => A
  er := fun r => -(Complex.I * A / 2) * r
  hp := fun r => -(Complex.I * A / 2) * r
  ce := continuousOn_const
  ch := by fun_prop
  ampere_r := by intros; norm_num
  faraday_p := by intro r _; norm_num; exact hasDerivAt_const r A
  ampere_z := by
    intro r _
    have d := (hasDerivAt_id' r).ofReal_comp
    convert d.mul (d.const_mul (-(Complex.I * A / 2))) using 1
    push_cast
    ring

def monoE : Field := fun r j x =>
  (![ (sector 1).er r, 0, (sector 1).ez r ] : Fin 3 → ℂ) j * tone (0,1) x

def monoH : Field := fun r j x =>
  (![ 0, (sector 1).hp r, 0 ] : Fin 3 → ℂ) j * tone (0,1) x

theorem monopole :
    Torus.finite ρ monoE ∧ Torus.finite ρ monoH ∧
    Monopole.Projects 0 1 monoE (sector 1) (sector 0) ∧ (sector 1).ez 0 ≠ 0 := by
  have hc : Continuous (fun x : ℝ × Plane => tone (0,1) x.2) :=
    (tone _).continuous.comp continuous_snd
  refine ⟨finite_of_continuous _ ?_,finite_of_continuous _ ?_,?_,one_ne_zero⟩
  · intro j
    fin_cases j <;> simp [monoE,sector] <;> fun_prop
  · intro j
    fin_cases j <;> simp [monoH,sector] <;> fun_prop
  · intro r _
    unfold monoE
    simp only [single,↓reduceIte,mul_one]
    simp [sector]

def q (r : ℝ) : ℂ := (r:ℂ)^2 / 4

theorem dq (r : ℝ) : HasDerivAt q ((r:ℂ)/2) r := by
  convert ((hasDerivAt_id' r).ofReal_comp.pow 2).div_const 4 using 1
  · funext x
    simp only [q,Pi.pow_apply]
  norm_num
  ring

theorem cq : Continuous q := continuous_iff_continuousAt.mpr fun x => (dq x).continuousAt

set_option maxHeartbeats 500000 in

def kick : System 1 (Complex.I * (1:ℝ)) where
  er := fun r => 1 + q r
  ep := fun r => -1 + q r
  ez := fun r => Complex.I * r
  hr := fun r => -q r
  hp := q
  hz := fun r => -Complex.I * r
  cer := (continuous_const.add cq).continuousOn
  cep := (continuous_const.add cq).continuousOn
  cez := (continuous_const.mul Complex.continuous_ofReal).continuousOn
  chp := cq.continuousOn
  chz := (continuous_const.mul Complex.continuous_ofReal).continuousOn
  axis := by simp [q]
  faraday_r := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    push_cast
    field_simp
    ring
  ampere_r := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    push_cast
    field_simp
    ring
  faraday_p := by
    intro r _
    convert (hasDerivAt_id' r).ofReal_comp.const_mul Complex.I using 1
    push_cast
    ring
  ampere_p := by
    intro r _
    convert (hasDerivAt_id' r).ofReal_comp.const_mul (-Complex.I) using 1
    push_cast
    ring
  faraday_z := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    convert (dq r).const_add (-1) using 1
    simp [q, ← mul_assoc, ← pow_two]
    field_simp
    ring
  ampere_z := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    convert dq r using 1
    simp [q, ← mul_assoc, ← pow_two]
    field_simp
    ring
  div_e := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    convert (dq r).const_add 1 using 1
    simp [q, ← mul_assoc, ← pow_two]
    field_simp
    ring
  div_h := by
    intro r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    convert (dq r).neg using 1
    simp [q, ← mul_assoc, ← pow_two]
    field_simp
    ring

def pair (A B : ℂ) (x : Plane) :=
  (A - Complex.I * B) / 2 * tone (1,1) x + (A + Complex.I * B) / 2 * tone (-1,1) x

theorem retrieve (A B : ℂ) :
    coeff 0 (1,1) (pair A B) + coeff 0 (-1,1) (pair A B) = A ∧
    Complex.I * (coeff 0 (1,1) (pair A B) - coeff 0 (-1,1) (pair A B)) = B := by
  have linear (i j l : Index) (b c : ℂ) :
      coeff 0 i (fun x => b * tone j x + c * tone l x) =
      coeff 0 i (fun x => b * tone j x) + coeff 0 i (fun x => c * tone l x) := by
    have hi (m : Index) (d : ℂ) : Integrable (fun x => conj (tone i x) * (d * tone m x))
        average := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
    simp only [coeff,mFourierCoeff,twist,zero_mul,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,one_mul,smul_eq_mul,mFourier_neg,mul_add]
    exact integral_add (hi j b) (hi l c)
  unfold pair
  simp only [linear,single]
  norm_num
  constructor
  · ring
  · ring_nf
    simp [Complex.I_sq]

def dipE : Field := fun r => ![pair (kick.er r) 0, pair 0 (kick.ep r), pair (kick.ez r) 0]
def dipH : Field := fun r => ![pair 0 (kick.hr r), pair (kick.hp r) 0, pair 0 (kick.hz r)]

theorem pair_continuous {A B : ℝ → ℂ} (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun p : ℝ × Plane => pair (A p.1) (B p.1) p.2) := by
  unfold pair
  fun_prop

theorem dipole :
    Torus.finite ρ dipE ∧ Torus.finite ρ dipH ∧
    Represents 0 1 dipE dipH kick ∧ kick.er 0 - kick.hp 0 = 1 := by
  refine ⟨finite_of_continuous _ ?_,finite_of_continuous _ ?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact pair_continuous (A := kick.er) (B := fun _ => 0)
        (continuous_const.add cq) continuous_const
    · exact pair_continuous (A := fun _ => 0) (B := kick.ep)
        continuous_const (continuous_const.add cq)
    · exact pair_continuous (A := kick.ez) (B := fun _ => 0)
        (continuous_const.mul Complex.continuous_ofReal) continuous_const
  · intro j
    fin_cases j
    · exact pair_continuous (A := fun _ => 0) (B := kick.hr) continuous_const cq.neg
    · exact pair_continuous (A := kick.hp) (B := fun _ => 0) cq continuous_const
    · exact pair_continuous (A := fun _ => 0) (B := kick.hz)
        continuous_const (continuous_const.mul Complex.continuous_ofReal)
  · intro r _
    exact ⟨(retrieve (kick.er r) 0).1,(retrieve 0 (kick.ep r)).2,
      (retrieve (kick.ez r) 0).1,(retrieve 0 (kick.hr r)).2,
      (retrieve (kick.hp r) 0).1,(retrieve 0 (kick.hz r)).2⟩
  · simp [kick,q]

theorem synchronism : axial 0 (2 * Real.pi) (0,1) = 1 := by
  simp [axial,Real.pi_ne_zero]

/-- One can supply strictly positive exterior energies to balance any
of these nonzero bore fields in the reduced model. -/
theorem exterior (e h : Field) :
    ∃ ue uh : ℝ, 0 < ue ∧ 0 < uh ∧ energy ρ e + ue = energy ρ h + uh ∧ 0 < energy ρ e + ue := by
  have hz (f : Field) : 0 ≤ energy ρ f :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨energy ρ h + 1,energy ρ e + 1,?_,?_,by ring,?_⟩ <;> linarith [hz e,hz h]

end
end Cavity.Examples
