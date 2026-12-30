-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Green
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! The unbounded electric operator on the weighted Hilbert space.
The form identity and weak solvability of the shifted equation replace
a direct assumption of self-adjointness. -/
namespace Cavity.Operator

open LinearPMap Module
open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem self_adjoint (A : E →ₗ.[ℂ] E) (C : A.domain →ₗ[ℂ] F)
    (dense : Dense (A.domain : Set E))
    (form : ∀ x y : A.domain, ⟪A x,(y : E)⟫_ℂ = ⟪C x,C y⟫_ℂ)
    (solve : ∀ f : E, ∃ u : A.domain, ∀ v : A.domain,
      ⟪(u:E),(v:E)⟫_ℂ + ⟪C u,C v⟫_ℂ = ⟪f,(v:E)⟫_ℂ) :
    IsSelfAdjoint A ∧ (∀ x : A.domain, 0 ≤ (⟪A x,(x:E)⟫_ℂ).re) ∧
      ∀ x : A.domain, A x = 0 ↔ C x = 0 := by
  have symm : A.IsFormalAdjoint A := by
    intro x y
    rw [form, ← inner_conj_symm (x:E) (A y), form, inner_conj_symm]
  have onto (f : E) : ∃ u : A.domain, (u:E) + A u = f := by
    obtain ⟨u, hu⟩ := solve f
    refine ⟨u, ?_⟩
    have he : ∀ v : A.domain, ⟪(u:E)+A u-f,(v:E)⟫_ℂ = 0 := by
      intro v
      rw [inner_sub_left, inner_add_left, form, hu, sub_self]
    have hall : ∀ v : E, ⟪(u:E)+A u-f,v⟫_ℂ = 0 := by
      intro v
      refine dense.induction (P := fun w => ⟪(u:E)+A u-f,w⟫_ℂ = 0) ?_ ?_ v
      · exact fun w hw => he ⟨w,hw⟩
      · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  have adj : A.adjoint.IsFormalAdjoint A := adjoint_isFormalAdjoint dense
  have incl : A ≤ A.adjoint := IsFormalAdjoint.le_adjoint dense symm
  have full : A.adjoint.domain ≤ A.domain := by
    intro y hy
    let t : A.adjoint.domain := ⟨y,hy⟩
    obtain ⟨u,hu⟩ := onto (y + A.adjoint t)
    obtain ⟨v,hv⟩ := onto (y - (u:E))
    have he : ⟪y - (u:E), (v:E) + A v⟫_ℂ = 0 := by
      have ha : ⟪y,A v⟫_ℂ = ⟪A.adjoint t,(v:E)⟫_ℂ := (adj t v).symm
      rw [inner_sub_left, inner_add_right, inner_add_right, ha, ← symm u v,
          ← inner_add_left, ← inner_add_left, hu, sub_self]
    rw [hv] at he
    have hyu := sub_eq_zero.mp (inner_self_eq_zero.mp he)
    exact hyu.symm ▸ u.property
  refine ⟨isSelfAdjoint_def.mpr (eq_of_le_of_domain_eq incl (le_antisymm incl.1 full)).symm,
    ?_, ?_⟩
  · intro x
    rw [form, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖C x‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  · intro x
    constructor
    · intro h
      have hx := form x x
      rw [h, inner_zero_left] at hx
      exact inner_self_eq_zero.mp hx.symm
    · intro h
      have hz : ∀ y : A.domain, ⟪A x,(y:E)⟫_ℂ = 0 := by
        intro y
        rw [form,h,inner_zero_left]
      have eq : ⟪A x,A x⟫_ℂ = 0 :=
        dense.induction (P := fun y => ⟪A x,y⟫_ℂ = 0) (fun y hy => hz ⟨y,hy⟩)
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (A x)
      exact inner_self_eq_zero.mp eq

omit [CompleteSpace E] in
/-- Orthogonal Hodge splitting of the curl kernel. The identification of
G as the closed gradient subspace comes from the potential problem. -/
theorem split_kernel (K G : Submodule ℂ E) [G.HasOrthogonalProjection] (incl : G ≤ K) :
    K = G ⊔ (K ⊓ Gᗮ) ∧ Disjoint G (K ⊓ Gᗮ) := by
  constructor
  · apply le_antisymm _ (sup_le incl inf_le_left)
    intro x hx
    have hg : G.starProjection x ∈ G := (G.orthogonalProjectionOnto x).property
    have hw : x - G.starProjection x ∈ K ⊓ Gᗮ :=
      ⟨K.sub_mem hx (incl hg), G.sub_starProjection_mem_orthogonal x⟩
    exact Submodule.mem_sup.mpr ⟨_,hg,_,hw,add_sub_cancel _ _⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    exact inner_self_eq_zero.mp (G.inner_right_of_mem_orthogonal hx hy.2)

/-- On the kernel complement, symmetry of the inverse follows by testing
the two weak equations against one another. Compactness enters separately. -/
theorem compact_inverse (T : E →L[ℂ] E) (curl : E → F)
    (green : ∀ x y : E, ⟪x,T y⟫_ℂ = ⟪curl x,curl y⟫_ℂ)
    (compact : IsCompactOperator T) :
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  have hs : T.IsSymmetric := by
    intro x y
    change ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ
    rw [← inner_conj_symm (T x) y,green,inner_conj_symm,green]
  exact ⟨hs, ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot compact hs,
    fun z hz => ContinuousLinearMap.finite_dimensional_eigenspace compact z hz⟩

end Cavity.Operator
