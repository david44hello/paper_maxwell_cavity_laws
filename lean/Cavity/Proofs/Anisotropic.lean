-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Jump
public import Cavity.Proofs.Stress

@[expose] public section

/-! Constant real symmetric permittivity. The displacement D replaces
εE in the electric stress. The electric term alone jumps because H has
the same trace on both sides and permeability is constant. -/
namespace Cavity.Anisotropic
open Stress
noncomputable section

theorem exchange (A : Tensor3) (sym : ∀ i j, A i j = A j i) (E F : Field3) :
    pairing E (applyTensor A F) = pairing F (applyTensor A E) := by
  have eq (E F : Field3) : pairing E (applyTensor A F) =
      ∑ i, ∑ j, A i j * prodRe (E i) (F j) := by
    unfold pairing applyTensor
    apply Finset.sum_congr rfl
    intro i _
    simp only [prodRe, map_sum, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [eq,eq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sym j i,prodRe_coords,prodRe_coords]
  ring

set_option maxHeartbeats 1000000 in
theorem electric_div (E D : Field3) (dE dD : Deriv3)
    (work : ∀ k, pairing E (dD k) = pairing (dE k) D) (i : Fin 3) :
    4 * tensorDiv (dElectric E D dE dD) i =
      2 * prodRe (E i) (fieldDiv dD) - 2 * crossRe D (curl dE) i := by
  fin_cases i <;>
    simp +decide [tensorDiv,dElectric,work,kronecker,fieldDiv,crossRe,curl,cyclicPair,
      Fin.sum_univ_three,prodRe_coords] <;>
    simp [pairing,Fin.sum_univ_three,prodRe_coords] <;> ring

set_option maxHeartbeats 800000 in
theorem cancellation (D H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * D i)) (i : Fin 3) :
    crossRe D (curl dE) i + μ * crossRe H (curl dH) i = 0 := by
  fin_cases i <;>
    simp +decide [crossRe,cyclicPair,ce,ch,prodRe_coords,Complex.mul_re,Complex.mul_im] <;> ring

theorem divergence (A : Tensor3) (sym : ∀ i j, A i j = A j i)
    (E H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * applyTensor A E i))
    (de : fieldDiv (fun j => applyTensor A (dE j)) = 0)
    (dh : fieldDiv dH = 0) (i : Fin 3) :
    tensorDiv (fun l m n => dElectric E (applyTensor A E) dE
      (fun j => applyTensor A (dE j)) l m n + dStressPart μ 0 H dH l m n) i = 0 := by
  have h₁ := electric_div E (applyTensor A E) dE (fun j => applyTensor A (dE j))
    (fun j => exchange A sym E (dE j)) i
  have h₂ := stressPart_divergence μ 0 H dH i
  have h₃ := cancellation _ _ _ _ μ ω ce ch i
  rw [de,prodRe_zero] at h₁
  simp only [show weightedDiv μ 0 H dH = 0 by simp [weightedDiv,dh],prodRe_zero,
    Pi.zero_apply] at h₂
  unfold tensorDiv at *
  rw [Finset.sum_add_distrib]
  linear_combination h₁/4 + h₂/4 - h₃/2

open Jump

theorem normal_square (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * corr x y := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    corr,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The order assumption on the inner permittivity is its quadratic
form inequality against the exterior scalar. -/
theorem interface (A : FieldVec → FieldVec) (ε : ℝ) (he : 0 < ε)
    (dom : ∀ v, ε * fieldSq v ≤ work v (A v))
    (t : Tangent) (x y : ℂ) (normal : A (frame t x) none = (ε:ℂ) * y) :
    let E := frame t x
    let out := frame t y
    let jump := work E (A E) - ε * fieldSq E + ε * ‖x-y‖^2
    0 ≤ jump ∧
    (fun i => electricTraction E (A E) i - electricTraction out ((ε:ℂ) • out) i) =
      normalVec (-jump/4) := by
  intro E out jump
  refine ⟨add_nonneg (sub_nonneg.mpr (dom E)) (mul_nonneg he.le (sq_nonneg _)),?_⟩
  have w : work out ((ε:ℂ) • out) = ε * fieldSq out := by
    simp only [work,Pi.smul_apply,smul_eq_mul,← corr_scale,corr_self,fieldSq,tanSq,tangent]
    ring
  funext i
  cases i with
  | some j =>
    simp [electricTraction,E,out,normal,frame,normalVec]
  | none =>
    have n : A E none = (ε:ℂ) * y := normal
    simp only [electricTraction,n,w,Pi.smul_apply,smul_eq_mul,normalVec,↓reduceIte,jump]
    change (2 * corr x (↑ε * y) - work E (A E)) / 4 -
      (2 * corr y (↑ε * y) - ε * (‖y‖^2 + tanSq t)) / 4 =
      -(work E (A E) - ε * (‖x‖^2 + tanSq t) + ε * ‖x-y‖^2) / 4
    rw [← corr_scale,← corr_scale,corr_self,normal_square]
    ring

end
end Cavity.Anisotropic
