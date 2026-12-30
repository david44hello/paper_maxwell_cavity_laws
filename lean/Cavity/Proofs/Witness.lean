-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Dipole
public import Cavity.Proofs.Examples
public import Cavity.Proofs.FinitePipe
public import Cavity.Proofs.Measured

@[expose] public section

/-! Concrete consistency checks for the data interfaces. These examples
are not claimed to solve the complete boundary-value problem. -/

open MeasureTheory Real
namespace Cavity.Witness
noncomputable section

def waveData : Acceleration pairedCell where
  harmonic := 1
  standing := true
  paired := by
    intro _
    refine ⟨(0,-1), by decide, ?_⟩
    norm_num [pairedCell, pairedSpectrum]
  length := 1
  radius := 1
  k := 1
  eps := 32 / (9*π)
  eta := 9*π/32
  length_pos := by norm_num
  radius_pos := by norm_num
  k_pos := by norm_num
  eps_pos := by positivity
  eta_pos := by positivity
  vacuum := by
    change 32 / (9*π) * (9*π/32) * 1 = 1
    field_simp
  energy_pos := by rw [paired_example.1]; norm_num
  amplitude := 1
  phiE := 9/8
  phiE_pos := by norm_num
  te := 0
  te_nonneg := le_rfl
  monopole := by
    rw [paired_example.2.1]
    norm_num
    field_simp
    ring

theorem wave_nonzero : waveData.voltage ≠ 0 ∧ waveData.impedance = 1/6 := by
  norm_num [Acceleration.impedance, Acceleration.voltage, waveData, paired_example.1, pairedCell,
    Cell.energy, Spectrum.total, pairedSpectrum]

theorem dipole_nonzero : Dipole.Inputs 1 1 1 1 1 1 1 (100*π) 1 (-1) 2 0 2 := by
  constructor <;> norm_num [Dipole.bore_integral, Dipole.boreScale] <;> linarith [Real.pi_pos]

def sampleWeight : FinitePipe.Weight (fun y => 1 / (1+|y|)) where
  pos := by intro y; positivity
  cont := by fun_prop (disch := intro x; positivity)
  C := 1
  Cpos := by norm_num
  growth := by intro y; simp

def liner : Graded.Radial 1 1 1 1 where
  U := 1
  M := 5
  Mh := 5
  Eh := 0
  J := -1
  grad := 0
  G := 2/5
  eta_pos := by norm_num
  k_pos := by norm_num
  U_pos := by norm_num
  hmin_nonneg := by norm_num
  hmax_pos := by norm_num
  lower := by norm_num
  upper := by norm_num
  electric := by norm_num
  radial := by norm_num
  factor := by norm_num

def layers : Graded.Layers liner := ⟨1,2,1,by norm_num,by norm_num,by norm_num,
  rfl,by norm_num [liner]⟩

theorem strict_example : liner.G < 1/2 ∧ 0 < liner.G ∧ layers.ein < layers.eout := by
  norm_num [liner,layers]

open Rellich Stress Jump

/-- One sample of a propagating plane wave at unit impedance. The
electric and magnetic components are in the x and y directions. -/
def vol : VolumeData Unit where
  vol := Measure.dirac ()
  eps := fun _ => 1
  mu := 1
  omega := 1
  g := fun _ => 0
  E := fun _ => ![1,0,0]
  H := fun _ => ![0,1,0]
  dE := fun _ => ![0,0,![Complex.I,0,0]]
  dH := fun _ => ![0,0,![0,Complex.I,0]]
  mult := fun _ => 0
  jac := fun _ => radialJacobian

def wall : WallData Unit where
  surface := Measure.dirac ()
  eps := fun _ => 1
  mult := fun _ => normalVec 2
  en := fun _ => 0
  ht := fun _ => ![1,0]

def emptyLayer : InterfaceData Unit := ⟨0,0,0,0,0,0,0⟩
def emptyEnds : Ends Unit := ⟨0,0,0,0,0,0⟩

theorem sample_equations (x : Unit) :
    MaxwellAt (vol.eps x) vol.mu vol.omega (vol.g x) (vol.E x) (vol.H x)
      (vol.dE x) (vol.dH x) := by
  constructor
  · intro i; fin_cases i <;> norm_num [vol, curl, cyclicPair]
  · intro i; fin_cases i <;> norm_num [vol, curl, cyclicPair]
  · norm_num [vol, weightedDiv, fieldDiv, Fin.sum_univ_three]
  · norm_num [vol, fieldDiv, Fin.sum_univ_three]

theorem sample_energy : stored vol = 1/2 := by
  norm_num [stored,vol,absSq,Fin.sum_univ_three]

theorem admissible : Regular vol wall emptyLayer emptyEnds ∧ Measured vol wall 2 2 := by
  have eq : ∀ x, divergence vol x = -(1/2) := by
    intro x
    unfold divergence
    rw [multiplier_divergence (sample_equations x)]
    have h := radial_contraction (vol.eps x) vol.mu (vol.E x) (vol.H x)
    norm_num [vol,absSq,Fin.sum_univ_three] at h ⊢
    linarith
  constructor
  · constructor
    · exact Filter.Eventually.of_forall sample_equations
    · simp [emptyEnds]
    · simp [emptyLayer]
    · simp [emptyLayer]
    · simp [vol]
    · simp [vol]
    · simp [energyIntegrable,vol]
    · simp [metalIntegrable,wall]
    · simp [layerIntegrable,emptyLayer]
    · simp [endIntegrable,emptyEnds]
    · have h := metal wall vol.mu
      have hh : surfaceStress wall vol.mu = 2 := by
        norm_num [surfaceStress,wall,vol,normalVec,tanSq]
      have hz : endFlux emptyEnds vol.mu = 0 := by simp [endFlux,emptyEnds]
      have hj : layerFlux emptyLayer vol.mu = 0 := by simp [layerFlux,emptyLayer]
      rw [hz,hj]
      simp only [eq]
      have hd : (∫ _ : Unit, -(1/2 : ℝ) ∂vol.vol) = -(1/2) := by simp [vol]
      linarith
  · constructor
    · norm_num [vol]
    · simp [wall]
    · rw [sample_energy]; norm_num
    · norm_num
    · norm_num
    · simp [support,wall,normalVec]
    · simp [support,wall,normalVec]
    · simp [wall]
    · simp [wall]
    · simp [wall,support,magnetic]
    · simp [wall,support,electric]

end
end Cavity.Witness
