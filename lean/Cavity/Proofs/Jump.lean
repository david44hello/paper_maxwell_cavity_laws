-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Jump

open scoped ComplexConjugate
open MeasureTheory

noncomputable section

theorem corr_self (z : ℂ) : corr z z = ‖z‖ ^ 2 := by
  rw [corr, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem corr_scale (r : ℝ) (z w : ℂ) :
    r * corr z w = corr z ((r : ℂ) * w) := by
  simp only [corr, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem traction_tangent (ε μ : ℝ) (E H : FieldVec) (a : Fin 2) :
    traction ε μ E H (some a) =
      (ε * corr (E (some a)) (E none) +
       μ * corr (H (some a)) (H none)) / 2 := by
  simp [traction, stress]

theorem traction_normal (ε μ : ℝ) (E H : FieldVec) :
    traction ε μ E H none =
      (ε * (‖E none‖ ^ 2 - tanSq (tangent E)) +
       μ * (‖H none‖ ^ 2 - tanSq (tangent H))) / 4 := by
  simp [traction, stress, corr_self, fieldSq]
  ring

-- The PEC trace conditions are Eτ = 0 and Hn = 0.
theorem pec_traction (ε μ : ℝ) (en : ℂ) (h : Tangent) :
    traction ε μ (frame 0 en) (frame h 0) =
      normalVec ((ε * ‖en‖ ^ 2 - μ * tanSq h) / 4) := by
  funext i
  cases i with
  | none =>
      rw [traction_normal]
      simp [frame, tangent, normalVec, tanSq]
      ring
  | some a =>
      rw [traction_tangent]
      simp [frame, normalVec, corr]

theorem eq_dielectric {ε : ℝ} (hε : 0 < ε) (E : FieldVec) (D : ℂ)
    (hD : (ε : ℂ) * E none = D) :
    E = dielectric ε (tangent E) D := by
  have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  funext i
  cases i with
  | none =>
      change E none = D / (ε : ℂ)
      exact (eq_div_iff hne).2 ((mul_comm _ _).trans hD)
  | some a => rfl

theorem dielectric_displacement {ε : ℝ} (hε : 0 < ε)
    (e : Tangent) (D : ℂ) :
    (ε : ℂ) * dielectric ε e D none = D := by
  have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  change (ε : ℂ) * (D / (ε : ℂ)) = D
  field_simp [hne]

theorem dielectric_tangent {ε : ℝ} (hε : 0 < ε) (μ : ℝ)
    (e : Tangent) (D : ℂ) (H : FieldVec) (a : Fin 2) :
    traction ε μ (dielectric ε e D) H (some a) =
      (corr (e a) D + μ * corr (H (some a)) (H none)) / 2 := by
  rw [traction_tangent, corr_scale, dielectric_displacement hε]
  rfl

theorem dielectric_normal {ε : ℝ} (hε : 0 < ε) (μ : ℝ)
    (e : Tangent) (D : ℂ) (H : FieldVec) :
    traction ε μ (dielectric ε e D) H none =
      (‖D‖ ^ 2 / ε - ε * tanSq e +
       μ * (‖H none‖ ^ 2 - tanSq (tangent H))) / 4 := by
  have hn : ‖(ε : ℂ)‖ = ε := by
    simp [Real.norm_eq_abs, abs_of_pos hε]
  rw [traction_normal]
  change (ε * (‖D / (ε : ℂ)‖ ^ 2 - tanSq e) +
    μ * (‖H none‖ ^ 2 - tanSq (tangent H))) / 4 = _
  rw [norm_div, hn, div_pow]
  field_simp [hε.ne']

theorem jump_tangent {εi εo : ℝ} (hi : 0 < εi) (ho : 0 < εo)
    (μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) (a : Fin 2) :
    jump εi εo μ e D H (some a) = 0 := by
  rw [jump, Pi.sub_apply, dielectric_tangent hi, dielectric_tangent ho, sub_self]

theorem jump_normal {εi εo : ℝ} (hi : 0 < εi) (ho : 0 < εo)
    (μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) :
    jump εi εo μ e D H none =
      -((εi - εo) / 4) * (tanSq e + ‖D‖ ^ 2 / (εi * εo)) := by
  rw [jump, Pi.sub_apply, dielectric_normal hi, dielectric_normal ho]
  field_simp [hi.ne', ho.ne']
  ring

theorem jump_eq {εi εo : ℝ} (hi : 0 < εi) (ho : 0 < εo)
    (μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) :
    jump εi εo μ e D H =
      normalVec (-((εi - εo) / 4) * (tanSq e + ‖D‖ ^ 2 / (εi * εo))) := by
  funext i
  cases i with
  | none => exact jump_normal hi ho μ e D H
  | some a => exact jump_tangent hi ho μ e D H a

theorem corr_phase {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) :
    corr (u * z) (u * w) = corr z w := by
  have h : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  unfold corr
  rw [map_mul, show u * z * (conj u * conj w) =
    (u * conj u) * (z * conj w) by ring, h, one_mul]

theorem stress_phase {u : ℂ} (hu : ‖u‖ = 1) (ε μ : ℝ) (E H : FieldVec) :
    stress ε μ (phase u E) (phase u H) = stress ε μ E H := by
  funext i j
  simp only [stress, fieldSq, tanSq, tangent, phase, corr_phase hu,
    norm_mul, hu, one_mul]

theorem traction_phase {u : ℂ} (hu : ‖u‖ = 1) (ε μ : ℝ) (E H : FieldVec) :
    traction ε μ (phase u E) (phase u H) = traction ε μ E H := by
  funext i
  unfold traction
  rw [stress_phase hu]

theorem flux_normal (X : RealVec) (p : ℝ) :
    flux X (normalVec p) = X none * p := by
  simp [flux, normalVec]

-- These integral identities use a.e. equality of the displayed integrands.
-- Trace existence, the boundary conditions and integrability for applying
-- the divergence theorem must be established separately in the PDE setting.
variable {α : Type*} [MeasurableSpace α] (σ : Measure α)

theorem integral_neg_pec_flux (ε : α → ℝ) (μ : ℝ) (X : α → RealVec)
    (en : α → ℂ) (h : α → Tangent) :
    (∫ x, -flux (X x) (traction (ε x) μ (frame 0 (en x)) (frame (h x) 0)) ∂σ) =
      ∫ x, X x none * (μ * tanSq (h x) - ε x * ‖en x‖ ^ 2) / 4 ∂σ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pec_traction, flux_normal]
  ring

theorem integral_neg_jump_flux (εi εo : α → ℝ) (μ : ℝ) (X : α → RealVec)
    (e : α → Tangent) (D : α → ℂ) (H : α → FieldVec)
    (hi : ∀ᵐ x ∂σ, 0 < εi x) (ho : ∀ᵐ x ∂σ, 0 < εo x) :
    (∫ x, -flux (X x) (jump (εi x) (εo x) μ (e x) (D x) (H x)) ∂σ) =
      ∫ x, X x none * ((εi x - εo x) / 4) *
        (tanSq (e x) + ‖D x‖ ^ 2 / (εi x * εo x)) ∂σ := by
  apply integral_congr_ae
  filter_upwards [hi, ho] with x hxi hxo
  rw [jump_eq hxi hxo, flux_normal]
  ring

-- The two end planes are identified on a common measured parameter space.
-- They use the same positive axial direction, periodic X and ε, and
-- opposite outward orientations, hence the subtraction of the integrals.
theorem integral_end_flux_cancel (ε : α → ℝ) (μ : ℝ) (X : α → RealVec)
    (E H : α → FieldVec) (u : α → ℂ) (hu : ∀ᵐ x ∂σ, ‖u x‖ = 1) :
    (∫ x, flux (X x) (traction (ε x) μ
      (phase (u x) (E x)) (phase (u x) (H x))) ∂σ) -
    (∫ x, flux (X x) (traction (ε x) μ (E x) (H x)) ∂σ) = 0 := by
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [traction_phase hx]

end

end Cavity.Jump
