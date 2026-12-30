-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Operator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! The graph norm on the form domain builds the shifted resolvent.
On the positive subspace the curl norm alone gives the unshifted
resolvent. In both constructions J is the inclusion in the weighted
space of electric fields. -/
namespace Cavity.Form
open LinearPMap Module
open scoped InnerProductSpace ComplexConjugate

section Test
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The PEC domain is given by graph closure of the test fields.
The magnetic weak curl equation need only hold on those tests. -/
theorem weak_green (test : Set (E × F)) (e : E) (h : F) (ce : F) (ch : E)
    (pec : (e,ce) ∈ closure test)
    (weak : ∀ t ∈ test, ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ) :
    ⟪ce,h⟫_ℂ = ⟪e,ch⟫_ℂ := by
  have hc : IsClosed {t : E × F | ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun t ht => weak t ht) hc pec

theorem weak_balance (test : Set (E × F)) (e : E) (h : F) (ce : F) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (hne : e ≠ 0 ∨ h ≠ 0)
    (pec : (e,ce) ∈ closure test)
    (weak : ∀ t ∈ test, ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ)
    (faraday : ce = (Complex.I * ω) • h) (ampere : ch = -(Complex.I * ω) • e) :
    ‖e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 ∧
    ‖h‖ ^ 2 / 4 = ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 4) / 2 ∧ 0 < ‖h‖ ^ 2 / 4 := by
  exact equipartition e h ce ch ω hw hne faraday ampere (weak_green test _ _ _ _ pec weak)

end Test

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem dual_injective (J : V →L[ℂ] E) (hd : DenseRange J) (g : E)
    (hg : J.adjoint g = 0) : g = 0 := by
  have hall : ∀ z : E, ⟪g,z⟫_ℂ = 0 := by
    intro z
    refine hd.induction_on z (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
    intro v
    rw [← J.adjoint_inner_left, hg, inner_zero_left]
  exact inner_self_eq_zero.mp (hall _)

/-- The domain identification is the usual one for the operator of a
closed form. No density of its operator domain or shifted solvability
is assumed. -/
theorem from_graph {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : V →L[ℂ] E) (C : V →L[ℂ] F) (hd : DenseRange J)
    (graph : ∀ u v : V, ⟪u,v⟫_ℂ = ⟪J u,J v⟫_ℂ + ⟪C u,C v⟫_ℂ)
    (A : E →ₗ.[ℂ] E) (lift : A.domain →ₗ[ℂ] V) (incl : ∀ u, J (lift u) = (u:E))
    (form : ∀ u v, ⟪A u,J v⟫_ℂ = ⟪C (lift u),C v⟫_ℂ)
    (domain : ∀ u : V, ∀ y : E, (∀ v : V, ⟪y,J v⟫_ℂ = ⟪C u,C v⟫_ℂ) →
      ∃ x : A.domain, (x:E) = J u ∧ A x = y) :
    IsSelfAdjoint A ∧ (∀ x : A.domain, 0 ≤ (⟪A x,(x:E)⟫_ℂ).re) ∧
      (∀ x : A.domain, A x = 0 ↔ C (lift x) = 0) ∧
      ∀ g : E, ∃ x : A.domain, (x:E) = J (J.adjoint g) ∧ (x:E) + A x = g := by
  have shifted (g : E) : ∃ x : A.domain, (x:E) = J (J.adjoint g) ∧ (x:E) + A x = g := by
    obtain ⟨x,hx,hy⟩ := domain (J.adjoint g) (g - J (J.adjoint g)) (fun v => by
      rw [inner_sub_left,← J.adjoint_inner_left,graph]
      abel)
    exact ⟨x,hx,by rw [hy,hx,add_sub_cancel]⟩
  have dense : Dense (A.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨x,hx,_⟩ := shifted g
    have hm : J (J.adjoint g) ∈ A.domain.topologicalClosure :=
      A.domain.le_topologicalClosure (hx ▸ x.property)
    have h0 := Submodule.inner_right_of_mem_orthogonal hm hg
    rw [← J.adjoint_inner_right] at h0
    exact dual_injective J hd g (inner_self_eq_zero.mp h0)
  have hform (u v : A.domain) : ⟪A u,(v:E)⟫_ℂ = ⟪C (lift u),C (lift v)⟫_ℂ := by
    rw [← incl v,form]
  have h := Operator.self_adjoint A (C.toLinearMap.comp lift) dense hform (fun g => by
    obtain ⟨x,_,hx⟩ := shifted g
    refine ⟨x,fun v => ?_⟩
    rw [← hx,inner_add_left,hform]
    rfl)
  exact ⟨h.1,h.2.1,h.2.2,shifted⟩

theorem positive_resolvent (J : V →L[ℂ] E) (hd : DenseRange J)
    (hc : IsCompactOperator J) :
    let T := J.comp J.adjoint
    IsCompactOperator T ∧ (∀ x : E, x ≠ 0 → 0 < (⟪x,T x⟫_ℂ).re) ∧
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  intro T
  have hT : IsCompactOperator T := hc.comp_clm J.adjoint
  have green (x y : E) : ⟪x,T y⟫_ℂ = ⟪J.adjoint x,J.adjoint y⟫_ℂ :=
    (J.adjoint_inner_left _ _).symm
  refine ⟨hT,?_,Operator.compact_inverse T J.adjoint green hT⟩
  intro x hx
  rw [green,inner_self_eq_norm_sq_to_K]
  change 0 < ((‖J.adjoint x‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr (mt (dual_injective J hd x) hx))

end Cavity.Form
