-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Stress

noncomputable section

open scoped ComplexConjugate

theorem prodRe_coords (z w : ℂ) :
    prodRe z w = z.re * w.re + z.im * w.im := by
  simp [prodRe, Complex.mul_re]

theorem prodRe_self (z : ℂ) : prodRe z z = Complex.normSq z := by
  simp [prodRe, Complex.mul_conj]

theorem prodRe_zero (z : ℂ) : prodRe z 0 = 0 := by
  simp [prodRe]

set_option maxHeartbeats 1600000 in
/-- The stress divergence of one field before imposing Maxwell's equations.
The three terms retain the weighted divergence, coefficient gradient,
and curl contributions separately. -/
theorem stressPart_divergence (a : ℝ) (g : Real3) (F : Field3)
    (D : Deriv3) (i : Fin 3) :
    4 * tensorDiv (dStressPart a g F D) i =
      2 * prodRe (F i) (weightedDiv a g F D) -
      g i * absSq F - 2 * a * crossRe F (curl D) i := by
  fin_cases i <;>
    simp +decide [tensorDiv, dStressPart, stressPart, kronecker, dAbsSq,
      weightedDiv, fieldDiv, crossRe, curl, cyclicPair, Fin.sum_univ_three,
      prodRe_coords, Complex.mul_re, Complex.mul_im] <;>
    ring

variable {ε μ ω : ℝ} {g : Real3} {E H : Field3} {dE dH : Deriv3}

set_option maxHeartbeats 800000 in
/-- The electric and magnetic curl terms cancel for real frequency
and real material coefficients, with arbitrary complex field phases. -/
theorem curl_cancellation (h : MaxwellAt ε μ ω g E H dE dH) (i : Fin 3) :
    ε * crossRe E (curl dE) i + μ * crossRe H (curl dH) i = 0 := by
  fin_cases i <;>
    simp +decide [crossRe, cyclicPair, h.curlE, h.curlH, prodRe_coords,
      Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Part (C) of the Master Lemma, pointwise divergence in every Cartesian component. -/
theorem stress_divergence (h : MaxwellAt ε μ ω g E H dE dH) (i : Fin 3) :
    tensorDiv (dStress ε μ g E H dE dH) i = -(g i * absSq E) / 4 := by
  have hμ : weightedDiv μ 0 H dH = 0 := by
    simp [weightedDiv, h.divH]
  have he := stressPart_divergence ε g E dE i
  have hm := stressPart_divergence μ 0 H dH i
  have hc := curl_cancellation h i
  rw [h.divE, prodRe_zero] at he
  simp only [hμ, prodRe_zero, Pi.zero_apply] at hm
  have hsplit :
      tensorDiv (dStress ε μ g E H dE dH) i =
        tensorDiv (dStressPart ε g E dE) i +
        tensorDiv (dStressPart μ 0 H dH) i := by
    simp only [tensorDiv, dStress, Finset.sum_add_distrib]
  rw [hsplit]
  linear_combination (1 / 4) * he + (1 / 4) * hm - (1 / 2) * hc

/-- Pointwise multiplier identity before applying the divergence theorem. -/
theorem multiplier_divergence (h : MaxwellAt ε μ ω g E H dE dH)
    (X : Real3) (J : Tensor3) :
    fluxDiv (stress ε μ E H) (dStress ε μ g E H dE dH) X J =
      contract (stress ε μ E H) J - (∑ i, X i * g i) * absSq E / 4 := by
  calc
    _ = contract (stress ε μ E H) J +
        ∑ i, X i * tensorDiv (dStress ε μ g E H dE dH) i := by
      simp only [fluxDiv, contract, tensorDiv, Finset.sum_add_distrib,
        Finset.mul_sum]
    _ = _ := by
      simp only [stress_divergence h, Fin.sum_univ_three]
      ring

/-- Negative full trace, equal to the time-averaged energy density. -/
theorem radial_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) radialJacobian =
      (ε * absSq E + μ * absSq H) / 4 := by
  simp +decide [contract, radialJacobian, stress, stressPart, kronecker,
    absSq, Fin.sum_univ_three, prodRe_self]
  ring

/-- Negative transverse trace, retaining only the axial field energies. -/
theorem cylindrical_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) cylindricalJacobian =
      (ε * Complex.normSq (E 2) + μ * Complex.normSq (H 2)) / 2 := by
  simp +decide [contract, cylindricalJacobian, stress, stressPart, kronecker,
    absSq, Fin.sum_univ_three, prodRe_self]
  ring

/-- Radial volume integrand after clearing the wall factor of four. -/
theorem four_mul_radial_contraction (ε μ : ℝ) (E H : Field3) :
    4 * (-contract (stress ε μ E H) radialJacobian) =
      ε * absSq E + μ * absSq H := by
  rw [radial_contraction]
  ring

/-- Cylindrical volume integrand after clearing the wall factor of four. -/
theorem four_mul_cylindrical_contraction (ε μ : ℝ) (E H : Field3) :
    4 * (-contract (stress ε μ E H) cylindricalJacobian) =
      2 * (ε * Complex.normSq (E 2) + μ * Complex.normSq (H 2)) := by
  rw [cylindrical_contraction]
  ring

theorem slab_contraction (ε μ : ℝ) (e h : ℂ) :
    -4 * stress ε μ ![0,0,e] ![0,h,0] 0 0 =
      ε * Complex.normSq e + μ * Complex.normSq h := by
  simp [stress, stressPart, kronecker, absSq, Fin.sum_univ_three, prodRe_zero]
  ring

end

end Cavity.Stress
