-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Projection

@[expose] public section

/-! Green pairing in the electric and magnetic weighted spaces. Only
the curl values at the chosen fields are needed, avoiding a boundedness
assumption on either of the two unbounded differential operators. -/

namespace Cavity
open scoped InnerProductSpace ComplexConjugate

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The first curl is divided by μ, the second by ε. -/
theorem maxwell_green (e : E) (h : H) (ce : H) (ch : E) (ω : ℝ)
    (faraday : ce = (Complex.I * ω) • h)
    (ampere : ch = -(Complex.I * ω) • e)
    (green : ⟪ce, h⟫_ℂ = ⟪e, ch⟫_ℂ) :
    ω * ‖h‖ ^ 2 = ω * ‖e‖ ^ 2 := by
  rw [faraday, ampere, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at green
  have hi := congrArg Complex.im green
  simpa [Complex.mul_im, Complex.mul_re, mul_comm, pow_two, mul_assoc] using hi

theorem equipartition (e : E) (h : H) (ce : H) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (hne : e ≠ 0 ∨ h ≠ 0)
    (faraday : ce = (Complex.I * ω) • h)
    (ampere : ch = -(Complex.I * ω) • e)
    (green : ⟪ce, h⟫_ℂ = ⟪e, ch⟫_ℂ) :
    ‖e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 ∧
    ‖h‖ ^ 2 / 4 = ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 4) / 2 ∧ 0 < ‖h‖ ^ 2 / 4 := by
  have eq := mul_left_cancel₀ hw.ne' (maxwell_green e h ce ch ω faraday ampere green)
  refine ⟨by rw [eq], by rw [eq]; ring, ?_⟩
  rcases hne with he | hh
  · rw [eq]
    have := norm_pos_iff.mpr he
    positivity
  · have := norm_pos_iff.mpr hh
    positivity

/-- Assemble the precise scalar input to the projection theorems. -/
def fieldCell (e : E) (h : H) (ce : H) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (faraday : ce = (Complex.I * ω) • h)
    (ampere : ch = -(Complex.I * ω) • e)
    (green : ⟪ce, h⟫_ℂ = ⟪e, ch⟫_ℂ) (electric magnetic : Spectrum)
    (he : electric.total = ‖e‖ ^ 2 / 4)
    (hh : magnetic.total = ‖h‖ ^ 2 / 4) : Cell where
  electric := electric
  magnetic := magnetic
  omega := ω
  positive := hw
  green := by
    rw [he, hh, ← mul_div_assoc, ← mul_div_assoc,
        maxwell_green e h ce ch ω faraday ampere green]

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] in
theorem wall_positive {W : Type*} [NormedAddCommGroup W] (e : E) (h : H)
    (tangential : W) (hne : e ≠ 0 ∨ h ≠ 0)
    (extension : tangential = 0 → e = 0 ∧ h = 0) :
    0 < ‖tangential‖ ^ 2 := by
  have ht : tangential ≠ 0 := fun hz => by
    obtain ⟨he, hh⟩ := extension hz
    exact hne.elim (fun ne => ne he) (fun ne => ne hh)
  exact sq_pos_of_pos (norm_pos_iff.mpr ht)

/-- No topological assumption on the zero eigenspace enters this step. -/
theorem source_orthogonal (z : E) (potential : H)
    (kernel : Submodule ℂ E) (curl : E → H)
    (zeroCurl : ∀ v ∈ kernel, curl v = 0)
    (green : ∀ v ∈ kernel, ⟪v,z⟫_ℂ = ⟪curl v,potential⟫_ℂ) :
    z ∈ kernelᗮ := by
  intro v hv
  rw [green v hv, zeroCurl v hv, inner_zero_left]

end

/-- A real standing wave has conjugate Fourier coefficients after removal
of the global phase. The sign and phases disappear in its squared norm. -/
theorem conjugate_energy (z phase : ℂ) (hp : ‖phase‖ = 1) :
    ‖phase * conj z‖ ^ 2 = ‖z‖ ^ 2 ∧ ‖-(phase * conj z)‖ ^ 2 = ‖z‖ ^ 2 := by
  simp [hp]

end Cavity
