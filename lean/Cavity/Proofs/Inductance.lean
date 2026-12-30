-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Inductance

open scoped RealInnerProductSpace

/-!
The variational comparison and radius independence in Part B of Theorem 4.

The trial spaces consist of admissible real potentials. A current is
represented by the vector giving its source pairing on the trial space.
The curl takes values in a possibly different real inner product space.
Completeness is unnecessary once the weak solutions are supplied.

The normalization below gives twice the magnetic energy, so that the
diagonal source pairing gives the inductance for unit source strength.
-/

variable {V H W K : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {μ : ℝ} {C : V →ₗ[ℝ] H} {D : W →ₗ[ℝ] K}

namespace IsWeakSolution

variable {J F A B : V}

/-- The exact deficit of any trial field from the optimal value. -/
theorem primal_gap (hA : IsWeakSolution μ C J A) (hμ : 0 < μ) (B : V) :
    ⟪J, A⟫ - primal μ C J B = ‖C (A - B)‖ ^ 2 / μ := by
  have hsym : ⟪C B, C A⟫ = ⟪C A, C B⟫ := real_inner_comm _ _
  unfold primal
  rw [map_sub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hsym, hA A, hA B]
  field_simp [hμ.ne']
  ring

/-- The weak solution attains the diagonal source pairing. -/
theorem primal_eq (hA : IsWeakSolution μ C J A) (hμ : 0 < μ) :
    primal μ C J A = ⟪J, A⟫ := by
  symm
  apply sub_eq_zero.mp
  rw [hA.primal_gap hμ A]
  simp

/-- Every admissible trial field gives a lower bound on the optimum. -/
theorem primal_le (hA : IsWeakSolution μ C J A) (hμ : 0 < μ) (B : V) :
    primal μ C J B ≤ ⟪J, A⟫ := by
  apply sub_nonneg.mp
  rw [hA.primal_gap hμ B]
  exact div_nonneg (sq_nonneg _) hμ.le

/-- The variational maximum exists and equals twice the magnetic energy. -/
theorem isGreatest_primal (hA : IsWeakSolution μ C J A) (hμ : 0 < μ) :
    IsGreatest (Set.range (primal μ C J)) ⟪J, A⟫ := by
  refine ⟨⟨A, hA.primal_eq hμ⟩, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact hA.primal_le hμ B

/-- Subtraction of weak equations requires no choice of gauge. -/
theorem sub (hA : IsWeakSolution μ C J A) (hB : IsWeakSolution μ C F B) :
    IsWeakSolution μ C (J - F) (A - B) := by
  intro X
  rw [map_sub, inner_sub_left, inner_sub_left, hA X, hB X, mul_sub]

/-- Reciprocity follows from the symmetry of the curl pairing. -/
theorem reciprocity (hA : IsWeakSolution μ C J A) (hμ : 0 < μ)
    (hB : IsWeakSolution μ C F B) :
    ⟪J, B⟫ = ⟪F, A⟫ := by
  apply mul_left_cancel₀ hμ.ne'
  rw [← hA B, ← hB A]
  exact real_inner_comm _ _

end IsWeakSolution

namespace CurlExtension

variable (E : CurlExtension C D)
variable {j a : V} {J A : W}

theorem curl_inner (a b : V) :
    ⟪D (E.extend a), D (E.extend b)⟫ = ⟪C a, C b⟫ := by
  rw [E.commutes a, E.commutes b]
  exact E.extendCurl.inner_map_map _ _

/-- Extension preserves the full trial functional. -/
theorem primal_extend (hp : E.PreservesPairing j J) (a : V) :
    primal μ D J (E.extend a) = primal μ C j a := by
  unfold primal
  rw [hp a, E.commutes a, E.extendCurl.norm_map]

/-- The excess is exactly the curl energy of the potential correction. -/
theorem excess_eq (hμ : 0 < μ) (hp : E.PreservesPairing j J)
    (ha : IsWeakSolution μ C j a) (hA : IsWeakSolution μ D J A) :
    ⟪J, A⟫ - ⟪j, a⟫ = ‖D (A - E.extend a)‖ ^ 2 / μ := by
  have h := hA.primal_gap hμ (E.extend a)
  rw [E.primal_extend hp a, ha.primal_eq hμ] at h
  exact h

/-- Domain monotonicity, applicable to either inclusion in the pipe bounds. -/
theorem monotonicity (hμ : 0 < μ) (hp : E.PreservesPairing j J)
    (ha : IsWeakSolution μ C j a) (hA : IsWeakSolution μ D J A) :
    ⟪j, a⟫ ≤ ⟪J, A⟫ := by
  apply sub_nonneg.mp
  rw [E.excess_eq hμ hp ha hA]
  exact div_nonneg (sq_nonneg _) hμ.le

variable {cutoff : W →ₗ[ℝ] V}

/-- Local support permits testing the extended field against arbitrary
cell tests, including those outside the range of extension. -/
theorem extend_weak (ha : IsWeakSolution μ C j a)
    (hp : E.PreservesPairing j J) (hloc : E.Localized cutoff a J) :
    IsWeakSolution μ D J (E.extend a) := by
  intro B
  have hc := hloc.1 B
  have hj := hloc.2 B
  rw [map_sub, inner_sub_right, E.curl_inner a (cutoff B)] at hc
  rw [inner_sub_right, hp (cutoff B)] at hj
  rw [sub_eq_zero.mp hc, sub_eq_zero.mp hj, ha (cutoff B)]

variable {j₁ j₂ a₁ a₂ : V} {J₁ J₂ A₁ A₂ : W}

/-- The extended difference of pipe solutions solves the cell equation
for the difference current. Neither individual extension need solve it. -/
theorem extend_difference
    (ha₁ : IsWeakSolution μ C j₁ a₁) (ha₂ : IsWeakSolution μ C j₂ a₂)
    (hp₁ : E.PreservesPairing j₁ J₁) (hp₂ : E.PreservesPairing j₂ J₂)
    (hloc : E.Localized cutoff (a₁ - a₂) (J₁ - J₂)) :
    IsWeakSolution μ D (J₁ - J₂) (E.extend (a₁ - a₂)) := by
  have hp : E.PreservesPairing (j₁ - j₂) (J₁ - J₂) := by
    intro b
    rw [inner_sub_left, inner_sub_left, hp₁ b, hp₂ b]
  exact E.extend_weak (ha₁.sub ha₂) hp hloc

/-- Pair the extended difference with each cell solution. Reciprocity
in both domains cancels all mixed terms in the diagonal excess. -/
theorem diagonal_excess_eq (hμ : 0 < μ)
    (ha₁ : IsWeakSolution μ C j₁ a₁) (ha₂ : IsWeakSolution μ C j₂ a₂)
    (hA₁ : IsWeakSolution μ D J₁ A₁) (hA₂ : IsWeakSolution μ D J₂ A₂)
    (hp₁ : E.PreservesPairing j₁ J₁) (hp₂ : E.PreservesPairing j₂ J₂)
    (hloc : E.Localized cutoff (a₁ - a₂) (J₁ - J₂)) :
    ⟪J₁, A₁⟫ - ⟪j₁, a₁⟫ = ⟪J₂, A₂⟫ - ⟪j₂, a₂⟫ := by
  have hd := E.extend_difference ha₁ ha₂ hp₁ hp₂ hloc
  have h₁ := hd.reciprocity hμ hA₁
  have h₂ := hd.reciprocity hμ hA₂
  rw [inner_sub_left, hp₁ (a₁ - a₂), inner_sub_right] at h₁
  rw [inner_sub_left, hp₂ (a₁ - a₂), inner_sub_right] at h₂
  have hc := hA₁.reciprocity hμ hA₂
  have hp := ha₁.reciprocity hμ ha₂
  linear_combination h₁ + h₂ - hc - hp

/-- Unit-normalized excess inductance is independent of the beam radius.
The support input is needed only for strictly ordered radii, and the
cutoff may depend on the pair. -/
theorem radius_independence {R : ℝ} (hμ : 0 < μ)
    (j a : Set.Ioo (0 : ℝ) R → V) (J A : Set.Ioo (0 : ℝ) R → W)
    (ha : ∀ r, IsWeakSolution μ C (j r) (a r))
    (hA : ∀ r, IsWeakSolution μ D (J r) (A r))
    (hp : ∀ r, E.PreservesPairing (j r) (J r))
    (hloc : ∀ r s : Set.Ioo (0 : ℝ) R, r < s →
      ∃ P : W →ₗ[ℝ] V, E.Localized P (a r - a s) (J r - J s))
    (r s : Set.Ioo (0 : ℝ) R) :
    ⟪J r, A r⟫ - ⟪j r, a r⟫ = ⟪J s, A s⟫ - ⟪j s, a s⟫ := by
  let f : Set.Ioo (0 : ℝ) R → ℝ :=
    fun t => ⟪J t, A t⟫ - ⟪j t, a t⟫
  have ordered : ∀ u v : Set.Ioo (0 : ℝ) R, u < v → f u = f v := by
    intro u v huv
    obtain ⟨P, hP⟩ := hloc u v huv
    exact E.diagonal_excess_eq hμ (ha u) (ha v) (hA u) (hA v)
      (hp u) (hp v) hP
  change f r = f s
  rcases lt_trichotomy r s with hrs | hrs | hsr
  · exact ordered r s hrs
  · rw [hrs]
  · exact (ordered s r hsr).symm

end CurlExtension
end Cavity.Inductance
