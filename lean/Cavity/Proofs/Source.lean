-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Axion
public import Cavity.Proofs.HOM
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! The positive form space V has the curl norm. Its inclusion in the
electric space is J and its curl is the isometry C. The axial trial
field H₀ supplies a weak curl by its action on all tests in V. -/
namespace Cavity.Source
open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (J : V →L[ℝ] E)

theorem coefficient (z e : E) (q : ℝ)
    (mode : J (J.adjoint e) = (1 / q^2) • e) :
    ⟪e,J (J.adjoint z)⟫ = ⟪e,z⟫ / q^2 := by
  rw [← J.adjoint_inner_left, J.adjoint_inner_right,mode,real_inner_smul_left]
  ring

theorem hom_shunt (e : HilbertBasis ℕ ℝ E) (j : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (hc : 0 < c) (he : 0 < ε) (vac : μ * ε * c^2 = 1)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n)
      (2 * ⟪j,μ • J (J.adjoint j)⟫) := by
  apply HOM.shunt e j _ μ ε c ω hω hc he vac
  intro n
  rw [real_inner_smul_right, coefficient J j _ _ (modes n), mul_div_assoc]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (C : V →ₗᵢ[ℝ] F)

theorem weak_solution (z : E) (v : V) :
    ⟪C v,C (J.adjoint z)⟫ = ⟪J v,z⟫ := by
  rw [C.inner_map_map,J.adjoint_inner_right]

theorem least (z : E) :
    IsLeast {t : ℝ | ∃ H : F, (∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) ∧ t = ‖H‖^2}
      (‖C (J.adjoint z)‖^2) := by
  refine ⟨⟨_,weak_solution J C z,rfl⟩,?_⟩
  rintro t ⟨H,hH,rfl⟩
  have he : ⟪C (J.adjoint z),H⟫ = ‖C (J.adjoint z)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,weak_solution,hH]
  have hn := sq_nonneg ‖H - C (J.adjoint z)‖
  rw [norm_sub_sq_real,real_inner_comm,he] at hn
  linarith

theorem inverse_moment (e : HilbertBasis ℕ ℝ E) (z : E) (ω : ℕ → ℝ) (c vol : ℝ)
    (hc : 0 < c) (hv : 0 < vol) (hω : ∀ n, 0 < ω n) (hz : ‖z‖^2 = vol)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol) 1 ∧
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol / ω n ^ 2) (‖C (J.adjoint z)‖^2 / (c^2 * vol)) := by
  have hg : ⟪z,J (J.adjoint z)⟫ = ‖C (J.adjoint z)‖^2 := by
    rw [← J.adjoint_inner_left,real_inner_self_eq_norm_sq,C.norm_map]
  let s : Axion.Spectrum E F := ⟨e,z,J (J.adjoint z),C (J.adjoint z),ω,c,vol,hc,hv,hω,
    hz,fun n => coefficient J z _ _ (modes n),hg⟩
  exact ⟨s.hasSum_formFactor,s.hasSum_inverseMoment⟩

/-- The orthogonal residual of the trial field after removing the
least-energy field and its gradient projection is exactly its harmonic
projection. K is the kernel specified by the weak curl test. -/
theorem split (z : E) (H : F) (K G M : Submodule ℝ F)
    [G.HasOrthogonalProjection] [M.HasOrthogonalProjection]
    (kernel : ∀ y, y ∈ K ↔ ∀ v, ⟪C v,y⟫ = 0)
    (grad : G ≤ K) (harm : M = K ⊓ Gᗮ)
    (source : ∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) :
    H = C (J.adjoint z) + G.starProjection H + M.starProjection H ∧
    ‖H‖^2 = ‖C (J.adjoint z)‖^2 + ‖G.starProjection H‖^2 + ‖M.starProjection H‖^2 := by
  let w := C (J.adjoint z)
  let g := G.starProjection H
  have hw (y) (hy : y ∈ K) : ⟪w,y⟫ = 0 := (kernel y).mp hy _
  have hg : g ∈ G := G.starProjection_apply_mem H
  have hK : H-w ∈ K := by
    apply (kernel _).mpr
    intro v
    rw [inner_sub_right, source,show ⟪C v,w⟫ = _ from weak_solution J C z v,sub_self]
  have hm : H-w-g ∈ M := by
    rw [harm]
    refine ⟨K.sub_mem hK (grad hg),?_⟩
    intro y hy
    have ht : ⟪y,H-g⟫ = 0 := G.sub_starProjection_mem_orthogonal H y hy
    rw [inner_sub_right] at ht
    rw [inner_sub_right,inner_sub_right,real_inner_comm w y,hw y (grad hy),sub_zero,ht]
  have hm' (y) (hy : y ∈ M) : y ∈ K ∧ y ∈ Gᗮ := by rwa [harm] at hy
  have hp : H-w-g = M.starProjection H := by
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal hm
    intro y hy
    rw [show H - (H-w-g) = w + g by abel,real_inner_comm,inner_add_left,hw y (hm' y hy).1,
        G.inner_right_of_mem_orthogonal hg (hm' y hy).2,add_zero]
  have de : H = w + g + M.starProjection H := by rw [← hp]; abel
  refine ⟨de,?_⟩
  have hM := hm' _ (M.starProjection_apply_mem H)
  have eq : ‖w + g + M.starProjection H‖^2 = ‖w‖^2 + ‖g‖^2 + ‖M.starProjection H‖^2 := by
    rw [norm_add_sq_real,inner_add_left,hw _ hM.1,G.inner_right_of_mem_orthogonal hg hM.2,
      norm_add_sq_real,hw _ (grad hg)]
    ring
  exact (congrArg (fun y => ‖y‖^2) de).trans eq

/-- The two deficits and the minimum follow from the same test
identity. Neither the weak solution nor its coefficients are inputs. -/
theorem geometric (e : HilbertBasis ℕ ℝ E) (z : E) (ω : ℕ → ℝ) (c vol Izz : ℝ)
    (hc : 0 < c) (hv : 0 < vol) (hω : ∀ n, 0 < ω n) (hz : ‖z‖^2 = vol)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n)
    (H : F) (K G M : Submodule ℝ F) [G.HasOrthogonalProjection] [M.HasOrthogonalProjection]
    (kernel : ∀ y, y ∈ K ↔ ∀ v, ⟪C v,y⟫ = 0)
    (grad : G ≤ K) (harm : M = K ⊓ Gᗮ)
    (source : ∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) (inertia : ‖H‖^2 = Izz / 4) :
    let S := ∑' n, ⟪e n,z⟫ ^ 2 / vol / ω n ^ 2
    IsLeast {t : ℝ | ∃ B : F, (∀ v, ⟪C v,B⟫ = ⟪J v,z⟫) ∧ t = ‖B‖^2} (S * (c^2*vol)) ∧
    S = Izz / (4*c^2*vol) - ‖G.starProjection H‖^2 / (c^2*vol)
        - ‖M.starProjection H‖^2 / (c^2*vol) ∧
    S ≤ Izz / (4*c^2*vol) := by
  have h := (inverse_moment J C e z ω c vol hc hv hω hz modes).2.tsum_eq
  have he := (split J C z H K G M kernel grad harm source).2
  rw [inertia] at he
  dsimp only
  rw [h]
  have hf : Izz = 4 * (‖C (J.adjoint z)‖^2 +
      ‖G.starProjection H‖^2 + ‖M.starProjection H‖^2) := by linarith only [he]
  rw [div_mul_cancel₀ _ (by positivity : c^2 * vol ≠ 0),hf]
  refine ⟨least J C z,?_,?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith [sq_nonneg ‖G.starProjection H‖,sq_nonneg ‖M.starProjection H‖]

end Cavity.Source
