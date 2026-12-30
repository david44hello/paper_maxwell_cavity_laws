-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Acceleration
public import Cavity.Proofs.Weights

@[expose] public section

/-! Wall bounds in energy units. A capital M denotes the magnetic surface
integral including μ₀. A subscript h denotes multiplication by the support
function before integration. -/

namespace Cavity.Wall

noncomputable section

variable {η k U M E Mh Eh lo hi R t er : ℝ}

theorem frontier (hη : 0 < η) (hk : 0 < k) (hU : 0 < U) (hM : 0 < M)
    (ht : 0 < t) (her : 0 < er) (hE : 0 ≤ E)
    (hs : 0 ≤ lo) (hr : hi ≤ R)
    (mag : Mh ≤ hi * M) (elec : lo * E ≤ Eh)
    (radial : Mh - Eh = 4 * U) :
    1 ≤ η * k * hi / (2 * geometric η k U M) -
      lo * er / (2 * t) * participation t er U E ∧
    geometric η k U M ≤ η * k * hi / 2 /
      (1 + lo * er / (2 * t) * participation t er U E) ∧
    η * k * hi / 2 / (1 + lo * er / (2 * t) * participation t er U E)
      ≤ η * k * R / 2 := by
  have hq : lo * er / (2 * t) * participation t er U E = lo * E / (4 * U) := by
    unfold participation
    field_simp
    ring
  have hg : η * k * hi / (2 * geometric η k U M) = hi * M / (4 * U) := by
    unfold geometric
    field_simp
    ring
  have hG : 0 < geometric η k U M := by unfold geometric; positivity
  have hD : 0 ≤ lo * E / (4 * U) := by positivity
  have hbar : 1 + lo * E / (4 * U) ≤ η * k * hi / (2 * geometric η k U M) := by
    rw [hg, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ (by positivity : 0 < 4 * U)]
    linarith
  have hpos : 0 < 1 + lo * E / (4 * U) := by positivity
  rw [hq]
  refine ⟨by linarith, ?_, ?_⟩
  · apply (le_div_iff₀ hpos).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 2 * geometric η k U M)).mp hbar
    linarith
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * geometric η k U M)).mp hbar
    have hy : 0 ≤ η * k * hi := le_trans (by positivity) h
    calc
      _ ≤ η * k * hi / 2 := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by gcongr

theorem sphere (hη : 0 < η) (hk : 0 < k) (hU : 0 < U) (hM : 0 < M)
    (ht : 0 < t) (her : 0 < er) (radial : R * M - R * E = 4 * U) :
    η * k * R / (2 * geometric η k U M) -
      R * er / (2 * t) * participation t er U E = 1 ∧
    (E = 0 → geometric η k U M = η * k * R / 2) := by
  unfold geometric participation
  constructor
  · field_simp
    linarith
  · intro h
    rw [h, mul_zero, sub_zero] at radial
    field_simp
    linear_combination -radial

theorem form_product {z V Ez Hz : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hU : 0 < U) (hM : 0 < M) (hV : 0 < V)
    (hcs : z ^ 2 ≤ V * Ez) (hm : Mh ≤ hi * M) (he : 0 ≤ Eh)
    (hh : 0 ≤ Hz) (hr : hi ≤ R) (cyl : Mh - Eh = 2 * (Ez + Hz)) :
    z ^ 2 / (V * (2 * U)) * geometric η k U M ≤ η * k * hi / 2 ∧
    η * k * hi / 2 ≤ η * k * R / 2 := by
  have hb : 2 * Ez ≤ hi * M := by linarith
  constructor
  · unfold geometric
    field_simp
    nlinarith only [hcs, mul_le_mul_of_nonneg_left hb hV.le]
  · gcongr

/-- The squared axial amplitude is separated from the transverse field.
Here Z is the total volume integral of ε₀ |Ez|² and P is I₀² - I₁². -/
theorem shunt_product {a L ω ε σ P Z Hz : ℝ} {A : ℂ}
    (hη : 0 < η) (hU : 0 < U) (hM : 0 < M)
    (hL : 0 < L) (ha : 0 < a) (hω : 0 < ω)
    (hσ : 0 < σ) (hP : 0 < P) (vacuum : ε * η * ω = k)
    (bore : 2 / σ * ε * Real.pi * a ^ 2 * L * ‖A‖ ^ 2 * P ≤ Z)
    (hm : Mh ≤ hi * M) (he : 0 ≤ Eh) (hz : 0 ≤ Hz)
    (cyl : Mh - Eh = 2 * (Z + Hz)) (hr : hi ≤ R) :
    geometric η k U M * (‖(L : ℂ) * A‖ ^ 2 / (ω * U)) ≤
      σ * η ^ 2 * L * hi / (2 * Real.pi * a ^ 2 * P) ∧
    σ * η ^ 2 * L * hi / (2 * Real.pi * a ^ 2 * P) ≤
      σ * η ^ 2 * L * R / (2 * Real.pi * a ^ 2 * P) := by
  have hb : 2 * (2 / σ * ε * Real.pi * a ^ 2 * L * ‖A‖ ^ 2 * P) ≤ hi * M := by
    linarith
  constructor
  · unfold geometric
    rw [← vacuum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    field_simp at hb ⊢
    linarith
  · gcongr

theorem peak_bound {a L V μ ε c σ P Z Hz b A W : ℝ}
    (hV : 0 < V) (hμ : 0 < μ) (hc : 0 < c)
    (hA : 0 < A) (hσ : 0 < σ) (vacuum : μ * ε * c ^ 2 = 1)
    (bore : 2 / σ * ε * Real.pi * a ^ 2 * L * A ^ 2 * P ≤ Z)
    (peak : μ * Mh ≤ 2 * V * b ^ 2) (hz : 0 ≤ Hz)
    (cyl : Mh - ε * W = 2 * (Z + Hz)) :
    2 / (σ * c ^ 2) * (Real.pi * a ^ 2 * L / V) * P +
      1 / c ^ 2 * (W / (2 * V * A ^ 2)) ≤ b ^ 2 / A ^ 2 := by
  have h : ε * (4 / σ * Real.pi * a ^ 2 * L * A ^ 2 * P + W) ≤ Mh := by
    rw [div_eq_mul_inv] at bore ⊢
    linarith
  have h1 := (mul_le_mul_of_nonneg_left h hμ.le).trans peak
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  rw [show ∀ z : ℝ, c ^ 2 * (μ * (ε * z)) = z from fun z => by
        linear_combination z * vacuum] at h2
  field_simp at h2 ⊢
  linarith

end
end Cavity.Wall
