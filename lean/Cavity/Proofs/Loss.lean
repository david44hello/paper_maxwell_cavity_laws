-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Graded
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Projected loss on an energy-normalized eigenspace. D maps modal
coefficients to dielectric fields in the weighted electric norm and H
to magnetic wall traces in the unweighted surface norm. -/
namespace Cavity.Loss
open Graded
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {V E F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : V →L[ℂ] E) (H : V →L[ℂ] F)

theorem entries (U ω Rs t : ℝ) (x y : V) :
    ⟪x,matrix D H U ω Rs t y⟫_ℂ =
      ((t / (2*U) : ℝ) : ℂ) * ⟪D x,D y⟫_ℂ +
      ((Rs / (2*ω*U) : ℝ) : ℂ) * ⟪H x,H y⟫_ℂ := by
  simp [matrix,inner_add_right,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

theorem symmetric (U ω Rs t : ℝ) : (matrix D H U ω Rs t).IsSymmetric := by
  intro x y
  change ⟪matrix D H U ω Rs t x,y⟫_ℂ = ⟪x,matrix D H U ω Rs t y⟫_ℂ
  rw [← inner_conj_symm,entries,entries]
  simp only [map_add,map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem quadratic (U ω Rs t : ℝ) (x : V) :
    ⟪x,matrix D H U ω Rs t x⟫_ℂ =
      ((participation D U x * t + Rs * ‖H x‖^2 / (2*ω*U) : ℝ) : ℂ) := by
  rw [entries,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,participation]
  change ↑(t / (2*U) : ℝ) * (‖D x‖:ℂ)^2 + ↑(Rs / (2*ω*U) : ℝ) * (‖H x‖:ℂ)^2 = _
  push_cast
  ring

theorem nonnegative {U ω Rs t : ℝ} (hu : 0 < U) (ho : 0 < ω)
    (hr : 0 < Rs) (ht : 0 < t) (x : V) :
    0 ≤ (⟪x,matrix D H U ω Rs t x⟫_ℂ).re := by
  rw [quadratic,Complex.ofReal_re,participation]
  positivity

variable {U ω μ η k lo hi Rs t : ℝ}

theorem identification (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (Rs t : ℝ) :
    LinerModes η k lo hi Rs t (participation D U) (matrix D H U ω Rs t).toLinearMap := by
  intro x hx
  obtain ⟨s,L,hl,hU,hM⟩ := geometry x hx
  refine ⟨s,L,hl,by unfold participation; positivity,?_⟩
  change ⟪x,matrix D H U ω Rs t x⟫_ℂ = _
  rw [quadratic,s.factor,hU,hM,show 2*η*k*U = 2*ω*U*μ by rw [mul_assoc 2 η k,scale]; ring]
  congr 2
  rw [div_div_eq_mul_div, mul_comm μ,← mul_assoc, mul_div_mul_right _ _ hμ.ne']

theorem liner_eigenvalue (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    {z : ℂ} (hz : Module.End.HasEigenvalue (matrix D H U ω Rs t).toLinearMap z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ matrix D H U ω Rs t x = z • x ∧
      participation D U x * t + 2 * Rs / (η * k * hi) ≤ z.re := by
  exact (identification D H geometry hu hμ scale Rs t).eigenvalue_floor hr ht hz

/-- For an eigenvector of the full first-order perturbation, a
Hermitian reactive term makes no contribution to the imaginary part.
No simultaneous diagonalization is used. -/
theorem right_eigenvector (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    (K : V →L[ℂ] V) (hK : K.IsSymmetric) (x : V) (hx : ‖x‖ = 1) (z : ℂ)
    (mode : K x - (Complex.I/2) • matrix D H U ω Rs t x = z • x) :
    -2 * z.im = (⟪x,matrix D H U ω Rs t x⟫_ℂ).re ∧
      participation D U x * t + 2 * Rs / (η*k*hi) ≤ -2 * z.im := by
  have conjEq : conj ⟪x,K x⟫_ℂ = ⟪x,K x⟫_ℂ := by
    rw [inner_conj_symm]
    exact hK x x
  have hIm := congrArg Complex.im conjEq
  rw [Complex.conj_im] at hIm
  have he := congrArg (fun y => ⟪x,y⟫_ℂ) mode
  simp only [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx] at he
  have hi' := congrArg Complex.im he
  norm_num [Complex.mul_im] at hi'
  have eq : -2 * z.im = (⟪x,matrix D H U ω Rs t x⟫_ℂ).re := by linarith
  exact ⟨eq,eq.symm ▸ ((identification D H geometry hu hμ scale Rs t).rayleigh_floor
    hr ht x hx).2⟩

end
end Cavity.Loss
