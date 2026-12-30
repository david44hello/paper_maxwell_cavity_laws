-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Multiplet

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonality of the projection residual characterizes the projection
and preserves every form factor in the eigenspace. -/
theorem formFactor_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) (source : H) (z : K)
    (hproj : ∀ y : K, ⟪(y : H), source - (z : H)⟫ = 0)
    (V : ℝ) (x : K) :
    formFactor V (x : H) source = formFactor V x z := by
  have h := hproj x
  rw [inner_sub_right, sub_eq_zero] at h
  change ‖⟪(x : H), source⟫‖ ^ 2 / V =
    ‖⟪(x : H), (z : H)⟫‖ ^ 2 / V
  rw [h]

private theorem re_inner_self (x : E) :
    (⟪x, x⟫).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

private theorem re_inner_product (x y : E) :
    (⟪x, y⟫ * ⟪y, x⟫).re = ‖⟪x, y⟫‖ ^ 2 := by
  have h : starRingEnd ℂ ⟪x, y⟫ = ⟪y, x⟫ := by
    rw [inner_conj_symm]
  rw [← h, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem unit_inner_self {x : E} (hx : ‖x‖ = 1) :
    ⟪x, x⟫ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hx]

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite orthonormal basis supplies the finite-dimensional eigenspace
structure needed for the multiplet Parseval identity. -/
theorem sum_formFactor (b : OrthonormalBasis ι ℂ E) (V : ℝ) (z : E) :
    ∑ i, formFactor V (b i) z = ‖z‖ ^ 2 / V := by
  have h := congrArg (fun y : E => (⟪z, y⟫).re) (b.sum_repr z)
  simp only [inner_sum, inner_smul_right, b.repr_apply_apply,
    Complex.re_sum, re_inner_product, re_inner_self] at h
  unfold formFactor
  rw [← Finset.sum_div, h]

/-- The multiplet sum is invariant under every change of orthonormal basis,
including a change of the finite indexing type. -/
theorem sum_formFactor_basis_independent
    (b : OrthonormalBasis ι ℂ E) (d : OrthonormalBasis κ ℂ E)
    (V : ℝ) (z : E) :
    ∑ i, formFactor V (b i) z = ∑ j, formFactor V (d j) z := by
  rw [sum_formFactor, sum_formFactor]

/-- The projection residual is `z - ⟪x,z⟫ • x` for a unit vector `x`.
The expression `x - ⟪x,z⟫ • x` would give a false equality criterion
even for a nontrivial positive scalar multiple of `x`. -/
theorem residual_norm_sq (z : E) {x : E} (hx : ‖x‖ = 1) :
    ‖z - ⟪x, z⟫ • x‖ ^ 2 = ‖z‖ ^ 2 - ‖⟪x, z⟫‖ ^ 2 := by
  have hp : ⟪x, z - ⟪x, z⟫ • x⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, unit_inner_self hx,
      mul_one, sub_self]
  calc
    _ = (⟪z - ⟪x, z⟫ • x, z - ⟪x, z⟫ • x⟫).re :=
      (re_inner_self _).symm
    _ = _ := by
      rw [inner_sub_left, inner_smul_left, hp, mul_zero, sub_zero,
        inner_sub_right, inner_smul_right, Complex.sub_re,
        re_inner_self, re_inner_product]

/-- No unit mode exceeds the total form factor of its eigenspace. -/
theorem formFactor_le_sum (b : OrthonormalBasis ι ℂ E)
    {V : ℝ} (hV : 0 < V) (z : E) {x : E} (hx : ‖x‖ = 1) :
    formFactor V x z ≤ ∑ i, formFactor V (b i) z := by
  rw [sum_formFactor, formFactor]
  apply div_le_div_of_nonneg_right _ hV.le
  rw [← sub_nonneg, ← residual_norm_sq z hx]
  exact sq_nonneg _

theorem norm_bright {z : E} (hz : z ≠ 0) :
    ‖bright z‖ = 1 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [bright, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']

theorem norm_smul_bright {z : E} (hz : z ≠ 0) :
    (‖z‖ : ℂ) • bright z = z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hz).ne'
  rw [bright, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- A nonzero projected source attains the entire multiplet sum. -/
theorem bright_attains (b : OrthonormalBasis ι ℂ E)
    (V : ℝ) {z : E} (hz : z ≠ 0) :
    formFactor V (bright z) z = ∑ i, formFactor V (b i) z := by
  have hi : ⟪bright z, z⟫ = (‖z‖ : ℂ) := by
    calc
      _ = ⟪bright z, (‖z‖ : ℂ) • bright z⟫ := by
        rw [norm_smul_bright hz]
      _ = _ := by
        rw [inner_smul_right, unit_inner_self (norm_bright hz), mul_one]
  rw [sum_formFactor, formFactor, hi, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]

/-- Every unit maximizer is a unimodular multiple of the bright mode. -/
theorem bright_unique (b : OrthonormalBasis ι ℂ E)
    {V : ℝ} (hV : 0 < V) {z : E} (hz : z ≠ 0)
    {x : E} (hx : ‖x‖ = 1)
    (he : formFactor V x z = ∑ i, formFactor V (b i) z) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ x = a • bright z := by
  rw [sum_formFactor, formFactor] at he
  have hs : ‖⟪x, z⟫‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa only [div_mul_cancel₀ _ hV.ne'] using
      congrArg (fun r : ℝ => r * V) he
  have hr := residual_norm_sq z hx
  rw [hs, sub_self] at hr
  let t : ℂ := ⟪x, z⟫
  have hzx : z = t • x :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_smul] at hzx
    exact hz hzx
  have hp : x = (t⁻¹ * (‖z‖ : ℂ)) • bright z := by
    rw [mul_smul, norm_smul_bright hz, hzx, smul_smul,
      inv_mul_cancel₀ ht, one_smul]
  refine ⟨t⁻¹ * (‖z‖ : ℂ), ?_, hp⟩
  simpa only [norm_smul, norm_bright hz, mul_one, hx] using
    (congrArg (fun y : E => ‖y‖) hp).symm

/-- Positive multiplet strength gives a normalized bright mode and
uniqueness up to a constant complex phase. -/
theorem positive_multiplet (b : OrthonormalBasis ι ℂ E)
    {V : ℝ} (hV : 0 < V) (z : E)
    (hpos : 0 < ∑ i, formFactor V (b i) z) :
    ‖bright z‖ = 1 ∧
    formFactor V (bright z) z = ∑ i, formFactor V (b i) z ∧
    ∀ x : E, ‖x‖ = 1 →
      formFactor V x z = ∑ i, formFactor V (b i) z →
      ∃ a : ℂ, ‖a‖ = 1 ∧ x = a • bright z := by
  have hz : z ≠ 0 := by
    intro h
    rw [sum_formFactor, h] at hpos
    simp at hpos
  exact ⟨norm_bright hz, bright_attains b V hz,
    fun _ hx he => bright_unique b hV hz hx he⟩

end Finite

/-- The inverse-moment ceiling bounds every finite degenerate block.
The geometric ceiling itself is an explicit analytic hypothesis. -/
theorem degenerate_block_bound
    (C ω : ℕ → ℝ) (s : Finset ℕ) {c V Izz ω₀ M : ℝ}
    (hc : 0 < c) (hV : 0 < V) (hI : 0 < Izz)
    (hC : ∀ n, 0 ≤ C n) (hω : ∀ n, 0 < ω n)
    (hdeg : ∀ n ∈ s, ω n = ω₀)
    (hsum : HasSum (fun n => C n / ω n ^ 2) M)
    (hceil : M ≤ Izz / (4 * c ^ 2 * V)) :
    4 * c ^ 2 * V / Izz * (∑ n ∈ s, C n) ≤ ω₀ ^ 2 := by
  have hsub : ∑ n ∈ s, C n / ω n ^ 2 ≤ M := by
    calc
      _ ≤ ∑' n, C n / ω n ^ 2 :=
        hsum.summable.sum_le_tsum s
          (fun n _ => div_nonneg (hC n) (sq_nonneg _))
      _ = M := hsum.tsum_eq
  have hb : (∑ n ∈ s, C n) ≤ Izz / (4 * c ^ 2 * V) * ω₀ ^ 2 := by
    calc
      _ = (∑ n ∈ s, C n / ω n ^ 2) * ω₀ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [← hdeg n hn, div_mul_cancel₀ _ (pow_ne_zero 2 (hω n).ne')]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsub.trans hceil) (sq_nonneg _)
  have hd : 0 < 4 * c ^ 2 * V := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hI]
  calc
    _ = (∑ n ∈ s, C n) * (4 * c ^ 2 * V) := mul_comm _ _
    _ ≤ Izz * ω₀ ^ 2 := hb
    _ = _ := mul_comm _ _

section Spectral

/-- Real part of the complex Hilbert basis expansion. -/
theorem hasSum_real_inner (b : HilbertBasis ℕ ℂ E) (z u : E) :
    HasSum (fun n => (⟪b n, u⟫ * ⟪z, b n⟫).re) (⟪z, u⟫).re := by
  have hu : HasSum (fun n => ⟪b n, u⟫ • b n) u := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr u
  have h := Complex.reCLM.hasSum ((innerSL ℂ z).hasSum hu)
  change HasSum (fun n => (⟪z, ⟪b n, u⟫ • b n⟫).re) (⟪z, u⟫).re at h
  simpa only [inner_smul_right] using h

/-- Completeness of the positive-frequency basis and the source
normalization are the analytic inputs to the unit sum rule. -/
theorem hasSum_formFactor (b : HilbertBasis ℕ ℂ E)
    (z : E) {V : ℝ} (hV : 0 < V) (hz : ‖z‖ ^ 2 = V) :
    HasSum (fun n => formFactor V (b n) z) 1 := by
  have h := (hasSum_real_inner b z z).div_const V
  simpa only [formFactor, re_inner_product, re_inner_self, hz,
    div_self hV.ne'] using h

private theorem re_div_real (a : ℂ) (r : ℝ) :
    (a / (r : ℂ)).re = a.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- The modal resolvent relation and the energy identity are explicit
analytic hypotheses. No PDE existence or regularity result is assumed
beyond these identities and the supplied complete Hilbert basis. -/
theorem hasSum_inverse_moment
    {W : Type*} [NormedAddCommGroup W]
    (b : HilbertBasis ℕ ℂ E) (z u : E) (w : W) (ω : ℕ → ℝ)
    {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (hω : ∀ n, 0 < ω n)
    (hcoeff : ∀ n, ⟪b n, u⟫ = ⟪b n, z⟫ / (((ω n / c) ^ 2 : ℝ) : ℂ))
    (henergy : (⟪z, u⟫).re = ‖w‖ ^ 2) :
    HasSum (fun n => formFactor V (b n) z / ω n ^ 2)
      (‖w‖ ^ 2 / (c ^ 2 * V)) := by
  have hterm (n : ℕ) :
      (⟪b n, u⟫ * ⟪z, b n⟫).re / (c ^ 2 * V) =
        formFactor V (b n) z / ω n ^ 2 := by
    rw [hcoeff n, div_mul_eq_mul_div, re_div_real, re_inner_product,
      formFactor]
    field_simp [hc.ne', hV.ne', (hω n).ne']
  have h := (hasSum_real_inner b z u).div_const (c ^ 2 * V)
  simpa only [hterm, henergy] using h

end Spectral

end

end Cavity.Multiplet
