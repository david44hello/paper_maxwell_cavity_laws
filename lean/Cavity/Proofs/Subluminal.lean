-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Dipole

@[expose] public section

/-! Subluminal dipole minimax after radial integration. The positive
factor common to the two energies is suppressed. The argument allows
an arbitrary quadrature component y in the free amplitude. -/
namespace Cavity.Subluminal
noncomputable section

theorem kick {β γ : ℝ} (g : γ^2*(1-β^2) = 1) (A B : ℂ) :
    let u := -Complex.I * γ/2 * (A + β*B)
    let v := -Complex.I * γ/2 * (β*A + B)
    2*Complex.I * γ * (u - β*v) = A := by
  dsimp only
  have hg : (γ:ℂ)^2*(1-(β:ℂ)^2) = 1 := by exact_mod_cast g
  ring_nf
  simp only [Complex.I_sq]
  linear_combination A * hg

theorem in_range {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    -1 ≤ optimum b c ∧ optimum b c < 0 := by
  exact ⟨le_max_left _ _, max_lt (by norm_num) (div_neg_of_neg_of_pos (by linarith) hc)⟩

theorem equal_split {a b c : ℝ} (hc : 0 < c) (h : c ≤ b) :
    optimum b c = -1 ∧ objective a b c (optimum b c) 0 = a - 2*b + c := by
  have hs : optimum b c = -1 := max_eq_left ((div_le_iff₀ hc).mpr (by linarith))
  rw [hs,objective]
  have he : electric a b c (-1) 0 = a - 2*b + c := by unfold electric; ring
  have hh : electric c b a (-1) 0 = a - 2*b + c := by unfold electric; ring
  rw [he,hh,max_self]
  exact ⟨rfl,rfl⟩

theorem minimax {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    let s := optimum b c
    objective a b c s 0 + c*((x-s)^2 + y^2) ≤ objective a b c x y := by
  intro s
  rcases le_total c b with h|h
  · obtain ⟨hs,he⟩ := equal_split (a := a) hc h
    unfold s
    rw [he,hs]
    rcases le_total (-1) x with hx|hx
    · apply le_trans _ (le_max_left _ _)
      unfold electric
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+1 by linarith)]
    · apply le_trans _ (le_max_right _ _)
      unfold electric
      have h₁ := mul_nonneg (sub_nonneg.mpr hba.le) (show 0 ≤ -(x+1) by linarith)
      have h₂ := mul_nonneg (sub_nonneg.mpr hca.le) (add_nonneg (sq_nonneg (x+1)) (sq_nonneg y))
      linarith only [h₁,h₂]
  · have hs : b+c*s = 0 := by
      have he : s = -b/c := max_eq_right ((le_div_iff₀ hc).mpr (by linarith))
      rw [he]
      field_simp
      ring
    have hr := in_range hb hc
    have hq : 0 ≤ 1 - s^2 := by
      have h₁ : -1 ≤ s := hr.1
      have h₂ : s < 0 := hr.2
      nlinarith
    have ht : electric c b a s 0 ≤ electric a b c s 0 := by
      unfold electric
      linarith only [mul_nonneg (sub_nonneg.mpr hca.le) hq]
    rw [objective,max_eq_left ht]
    apply le_trans _ (le_max_left _ _)
    unfold electric
    exact le_of_eq (by linear_combination (-2*(x-s)) * hs)

theorem unique {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    objective a b c x y = objective a b c (optimum b c) 0 ↔ x = optimum b c ∧ y = 0 := by
  constructor
  · intro eq
    have h := minimax hb hc hba hca x y
    dsimp only at h
    rw [eq,add_le_iff_nonpos_right] at h
    have hh := nonpos_of_mul_nonpos_right h hc
    constructor
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg (x-optimum b c)]
  · rintro ⟨rfl,rfl⟩
    rfl

end
end Cavity.Subluminal
