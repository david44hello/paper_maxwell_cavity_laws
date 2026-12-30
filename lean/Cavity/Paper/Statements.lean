-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Proofs.Acceleration
public import Cavity.Proofs.Anisotropic
public import Cavity.Proofs.Annulus
public import Cavity.Proofs.Axial
public import Cavity.Proofs.Axion
public import Cavity.Proofs.Bessel
public import Cavity.Proofs.Budget
public import Cavity.Proofs.Classification
public import Cavity.Proofs.Collar
public import Cavity.Proofs.CoreSphere
public import Cavity.Proofs.Cylinder
public import Cavity.Proofs.Cylindrical
public import Cavity.Proofs.Dipole
public import Cavity.Proofs.FinitePipe
public import Cavity.Proofs.Floquet
public import Cavity.Proofs.Form
public import Cavity.Proofs.Frequency
public import Cavity.Proofs.Geometry
public import Cavity.Proofs.Graded
public import Cavity.Proofs.Green
public import Cavity.Proofs.HOM
public import Cavity.Proofs.Inductance
public import Cavity.Proofs.Inertia
public import Cavity.Proofs.Infinite
public import Cavity.Proofs.Jacket
public import Cavity.Proofs.JacketLimit
public import Cavity.Proofs.JacketSolve
public import Cavity.Proofs.Jump
public import Cavity.Proofs.Kinematics
public import Cavity.Proofs.Loss
public import Cavity.Proofs.Measured
public import Cavity.Proofs.Mode
public import Cavity.Proofs.Monopole
public import Cavity.Proofs.Multiplet
public import Cavity.Proofs.Nested
public import Cavity.Proofs.Operator
public import Cavity.Proofs.PipeEnergy
public import Cavity.Proofs.PipeWeight
public import Cavity.Proofs.Polar
public import Cavity.Proofs.Projection
public import Cavity.Proofs.Radial
public import Cavity.Proofs.Rellich
public import Cavity.Proofs.Separation
public import Cavity.Proofs.Series
public import Cavity.Proofs.Shapes
public import Cavity.Proofs.Source
public import Cavity.Proofs.SphericalEnergy
public import Cavity.Proofs.Stress
public import Cavity.Proofs.Subluminal
public import Cavity.Proofs.Symmetry
public import Cavity.Proofs.Terminal
public import Cavity.Proofs.Torus
public import Cavity.Proofs.Wall
public import Cavity.Proofs.Weights
public import Cavity.Proofs.Window
public import Cavity.Proofs.Witness
public import Cavity.Proofs.Zero
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

/-! ## Subluminal -/

section

namespace Cavity.Subluminal
noncomputable section

theorem paper_kick {β γ : ℝ} (g : γ^2*(1-β^2) = 1) (A B : ℂ) :
    let u := -Complex.I * γ/2 * (A + β*B)
    let v := -Complex.I * γ/2 * (β*A + B)
    2*Complex.I * γ * (u - β*v) = A := by
  apply kick (β := β) (γ := γ) (g := g) (A := A) (B := B)

theorem paper_in_range {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    -1 ≤ optimum b c ∧ optimum b c < 0 := by
  apply in_range (b := b) (c := c) (hb := hb) (hc := hc)

theorem paper_equal_split {a b c : ℝ} (hc : 0 < c) (h : c ≤ b) :
    optimum b c = -1 ∧ objective a b c (optimum b c) 0 = a - 2*b + c := by
  apply equal_split (a := a) (b := b) (c := c) (hc := hc) (h := h)

theorem paper_minimax {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    let s := optimum b c
    objective a b c s 0 + c*((x-s)^2 + y^2) ≤ objective a b c x y := by
  apply minimax (a := a) (b := b) (c := c) (hb := hb) (hc := hc) (hba := hba) (hca := hca) (x := x)
    (y := y)

theorem paper_unique {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    objective a b c x y = objective a b c (optimum b c) 0 ↔ x = optimum b c ∧ y = 0 := by
  apply unique (a := a) (b := b) (c := c) (hb := hb) (hc := hc) (hba := hba) (hca := hca) (x := x)
    (y := y)

end
end Cavity.Subluminal
end

/-! ## Axial -/

section

namespace Cavity.Axial
open MeasureTheory Torus Set
noncomputable section

theorem paper_finite {ρ : Measure ℝ} {e : Cylinder.Field} (he : Torus.finite ρ e) :
    Torus.finite ρ (onlyZ e) := by
  apply finite (ρ := ρ) (e := e) (he := he)

theorem paper_component {ψ : ℝ} {n : ℤ} (e : Cylinder.Field) (r : ℝ)
    (_fiber : Integrable (e r 2) average) :
    density ψ (onlyZ e) (0,n) r = ‖coeff ψ (0,n) (e r 2)‖^2 := by
  apply component (ψ := ψ) (n := n) (e := e) (r := r)

theorem paper_axial_energy {ε L a k β ψ : ℝ} {n : ℤ} (e : Cylinder.Field)
    (tm : Monopole.Sector a k (k/β)) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1)
    (rep : ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 2) = tm.ez r)
    (_fibers : ∀ r ∈ Ioo 0 a, Integrable (e r 2) average) :
    modes (Cylinder.radial ε L a) ψ (onlyZ e) (0,n) =
      ε * Real.pi * a^2 * L / 4 * ‖tm.ez 0‖^2 * Series.radial (argument (k*a) β) := by
  apply axial_energy (ε := ε) (L := L) (a := a) (k := k) (β := β) (ψ := ψ) (n := n) (e := e)
    (tm := tm) (he := he) (hl := hl) (ha := ha) (hk := hk) (hb := hb) (hle := hle) (rep := rep)

theorem paper_longitudinal_floor {ε L a k β ψ Z : ℝ} {n : ℤ} (standing : Bool)
    (e h : Cylinder.Field) (tm : Monopole.Sector a k (k/β))
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1)
    (sync : axial ψ L (0,n) = k/β)
    (ef : Torus.finite (Cylinder.radial ε L a) e)
    (hs : standing = true → Cylinder.Standing (Cylinder.radial ε L a) ψ e h)
    (rep : ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 2) = tm.ez r)
    (inside : 4 * energy (Cylinder.radial ε L a) (onlyZ e) ≤ Z)
    (_fibers : ∀ r ∈ Ioo 0 a, Integrable (e r 2) average) :
    2 / wave standing * ε * Real.pi * a^2 * L * ‖tm.ez 0‖^2 *
      Series.radial (argument (k*a) β) ≤ Z := by
  apply longitudinal_floor (ε := ε) (L := L) (a := a) (k := k) (β := β) (ψ := ψ) (Z := Z) (n := n)
    (standing := standing) (e := e) (h := h) (tm := tm) (he := he) (hl := hl) (ha := ha) (hk := hk)
    (hb := hb) (hle := hle) (sync := sync) (ef := ef) (hs := hs) (rep := rep) (inside := inside)

end
end Cavity.Axial
end

/-! ## Loss -/

section

namespace Cavity.Loss
open Graded
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {V E F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : V →L[ℂ] E) (H : V →L[ℂ] F)

theorem paper_entries (U ω Rs t : ℝ) (x y : V)
    (_energy : 0 < U) (_frequency : 0 < ω) :
    ⟪x,matrix D H U ω Rs t y⟫_ℂ =
      ((t / (2*U) : ℝ) : ℂ) * ⟪D x,D y⟫_ℂ +
      ((Rs / (2*ω*U) : ℝ) : ℂ) * ⟪H x,H y⟫_ℂ := by
  apply entries (U := U) (ω := ω) (Rs := Rs) (t := t) (x := x) (y := y)

theorem paper_symmetric (U ω Rs t : ℝ)
    (_energy : 0 < U) (_frequency : 0 < ω) : (matrix D H U ω Rs t).IsSymmetric := by
  apply symmetric (U := U) (ω := ω) (Rs := Rs) (t := t)

theorem paper_quadratic (U ω Rs t : ℝ) (x : V)
    (_energy : 0 < U) (_frequency : 0 < ω) :
    ⟪x,matrix D H U ω Rs t x⟫_ℂ =
      ((participation D U x * t + Rs * ‖H x‖^2 / (2*ω*U) : ℝ) : ℂ) := by
  apply quadratic (U := U) (ω := ω) (Rs := Rs) (t := t) (x := x)

theorem paper_nonnegative {U ω Rs t : ℝ} (hu : 0 < U) (ho : 0 < ω)
    (hr : 0 < Rs) (ht : 0 < t) (x : V) :
    0 ≤ (⟪x,matrix D H U ω Rs t x⟫_ℂ).re := by
  apply nonnegative (U := U) (ω := ω) (Rs := Rs) (t := t) (hu := hu) (ho := ho) (hr := hr)
    (ht := ht) (x := x)

variable {U ω μ η k lo hi Rs t : ℝ}

theorem paper_identification (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (Rs t : ℝ)
    (_frequency : 0 < ω) :
    LinerModes η k lo hi Rs t (participation D U) (matrix D H U ω Rs t).toLinearMap := by
  apply identification (geometry := geometry) (hu := hu) (hμ := hμ) (scale := scale) (Rs := Rs)
    (t := t)

theorem paper_liner_eigenvalue (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    {z : ℂ} (hz : Module.End.HasEigenvalue (matrix D H U ω Rs t).toLinearMap z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ matrix D H U ω Rs t x = z • x ∧
      participation D U x * t + 2 * Rs / (η * k * hi) ≤ z.re := by
  apply liner_eigenvalue (geometry := geometry) (hu := hu) (hμ := hμ) (scale := scale) (hr := hr)
    (ht := ht) (z := z) (hz := hz)

theorem paper_right_eigenvector (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    (K : V →L[ℂ] V) (hK : K.IsSymmetric) (x : V) (hx : ‖x‖ = 1) (z : ℂ)
    (mode : K x - (Complex.I/2) • matrix D H U ω Rs t x = z • x) :
    -2 * z.im = (⟪x,matrix D H U ω Rs t x⟫_ℂ).re ∧
      participation D U x * t + 2 * Rs / (η*k*hi) ≤ -2 * z.im := by
  apply right_eigenvector (geometry := geometry) (hu := hu) (hμ := hμ) (scale := scale) (hr := hr)
    (ht := ht) (K := K) (hK := hK) (x := x) (hx := hx) (z := z) (mode := mode)

end
end Cavity.Loss
end

/-! ## Nested -/

section

open MeasureTheory
namespace Cavity.Rellich
open Stress

theorem paper_nested {X W I A : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace I] [Fintype A] (v : VolumeData X) (wall : WallData W)
    (layers : A → InterfaceData I)
    (inside : ∀ j, ∀ᵐ x ∂(layers j).surface, 0 < (layers j).inside x)
    (outside : ∀ j, ∀ᵐ x ∂(layers j).surface, 0 < (layers j).outside x)
    (eqs : ∀ᵐ x ∂v.vol, MaxwellAt (v.eps x) v.mu v.omega (v.g x)
      (v.E x) (v.H x) (v.dE x) (v.dH x))
    (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (hj : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (_energy : energyIntegrable v) (_wall : metalIntegrable wall v.mu)
    (_faces : ∀ i, layerIntegrable (layers i) v.mu)
    (gauss : metalFlux wall v.mu + ∑ i, layerFlux (layers i) v.mu =
      ∫ x, divergence v x ∂v.vol) :
    surfaceStress wall v.mu + ∑ i, interfaceStress (layers i) = 4 * stored v := by
  apply nested (X := X) (W := W) (I := I) (A := A) (v := v) (wall := wall) (layers := layers)
    (inside := inside) (outside := outside) (eqs := eqs) (hg := hg) (hj := hj) (_energy := _energy)
    (_wall := _wall) (_faces := _faces) (gauss := gauss)

end Cavity.Rellich
end

/-! ## Anisotropic -/

section

namespace Cavity.Anisotropic
open Stress
noncomputable section

theorem paper_exchange (A : Tensor3) (sym : ∀ i j, A i j = A j i) (E F : Field3) :
    pairing E (applyTensor A F) = pairing F (applyTensor A E) := by
  apply exchange (A := A) (sym := sym) (E := E) (F := F)

theorem paper_electric_div (E D : Field3) (dE dD : Deriv3)
    (work : ∀ k, pairing E (dD k) = pairing (dE k) D) (i : Fin 3) :
    4 * tensorDiv (dElectric E D dE dD) i =
      2 * prodRe (E i) (fieldDiv dD) - 2 * crossRe D (curl dE) i := by
  apply electric_div (E := E) (D := D) (dE := dE) (dD := dD) (work := work) (i := i)

theorem paper_cancellation (D H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * D i)) (i : Fin 3) :
    crossRe D (curl dE) i + μ * crossRe H (curl dH) i = 0 := by
  apply cancellation (D := D) (H := H) (dE := dE) (dH := dH) (μ := μ) (ω := ω) (ce := ce) (ch := ch)
    (i := i)

theorem paper_divergence (A : Tensor3) (sym : ∀ i j, A i j = A j i)
    (E H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * applyTensor A E i))
    (de : fieldDiv (fun j => applyTensor A (dE j)) = 0)
    (dh : fieldDiv dH = 0) (i : Fin 3) :
    tensorDiv (fun l m n => dElectric E (applyTensor A E) dE
      (fun j => applyTensor A (dE j)) l m n + dStressPart μ 0 H dH l m n) i = 0 := by
  apply divergence (A := A) (sym := sym) (E := E) (H := H) (dE := dE) (dH := dH) (μ := μ) (ω := ω)
    (ce := ce) (ch := ch) (de := de) (dh := dh) (i := i)

open Jump

theorem paper_normal_square (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * corr x y := by
  apply normal_square (x := x) (y := y)

theorem paper_interface (A : FieldVec → FieldVec) (ε : ℝ) (he : 0 < ε)
    (dom : ∀ v, ε * fieldSq v ≤ work v (A v))
    (t : Tangent) (x y : ℂ) (normal : A (frame t x) none = (ε:ℂ) * y) :
    let E := frame t x
    let out := frame t y
    let jump := work E (A E) - ε * fieldSq E + ε * ‖x-y‖^2
    0 ≤ jump ∧
    (fun i => electricTraction E (A E) i - electricTraction out ((ε:ℂ) • out) i) =
      normalVec (-jump/4) := by
  apply interface (A := A) (ε := ε) (he := he) (dom := dom) (t := t) (x := x) (y := y)
    (normal := normal)

end
end Cavity.Anisotropic
end

/-! ## Separation -/

section

namespace Cavity.Separation
open FinitePipe MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

theorem paper_first_bound {L δ : ℝ} (y : ℝ) :
    |y| * |window L δ y| ≤ 2 := by
  apply first_bound (L := L) (δ := δ) (y := y)

theorem paper_tail {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    y^2 * window L δ y ^ 2 * (1+|y|) ≤ 4+8/δ := by
  apply tail (L := L) (δ := δ) (hl := hl) (hd := hd) (y := y)

theorem paper_sinc_near : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc (0:ℝ) b, 1/2 ≤ sinc t := by
  apply sinc_near

theorem paper_diagonal_lower {W : ℝ → ℝ} {B b L δ q : ℝ}
    (hw : ∀ x, 0 < W x) (hb : 0 < b) (hB : 0 < B)
    (large : ∀ x, W x ≤ B) (hs : ∀ y ∈ Icc (0:ℝ) b, 1/2 ≤ sinc y)
    (hl : 0 < L) (hd : 0 < δ)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    b / (8*B) * L ≤ diag W L δ q := by
  apply diagonal_lower (W := W) (B := B) (b := b) (L := L) (δ := δ) (q := q) (hw := hw) (hb := hb)
    (hB := hB) (large := large) (hs := hs) (hl := hl) (hd := hd) (hi := hi)

theorem paper_far_peak {W : ℝ → ℝ} {C L δ q x : ℝ}
    (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (hx : x ≤ 0)
    (_weight : ∀ z, 0 < W z) :
    peak L δ q x ^ 2 / W x ≤ majorant C δ q x := by
  apply far_peak (W := W) (C := C) (L := L) (δ := δ) (q := q) (x := x) (hc := hc) (hg := hg)
    (hl := hl) (hd := hd) (hq := hq) (hx := hx)

theorem paper_cross_bound {W : ℝ → ℝ} {C L δ q t : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (ht : 0 < t)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    2*t * |cross W L δ q| ≤ 2*t^2 * diag W L δ q +
      C*(4+8/δ) * (∫ x : ℝ, (1+x^2)⁻¹) / q := by
  apply cross_bound (W := W) (C := C) (L := L) (δ := δ) (q := q) (t := t) (hw := hw) (he := he)
    (hc := hc) (hg := hg) (hl := hl) (hd := hd) (hq := hq) (ht := ht) (hi := hi)

theorem paper_decay {W : ℝ → ℝ} {C B δ : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hB : 0 < B) (large : ∀ x, W x ≤ B) (hd : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      Integrable (fun x => peak L δ q x ^ 2 / W x) →
      0 < diag W L δ q ∧ |cross W L δ q| < ε * diag W L δ q := by
  apply decay (W := W) (C := C) (B := B) (δ := δ) (hw := hw) (he := he) (hc := hc) (hg := hg)
    (hB := hB) (large := large) (hd := hd) (ε := ε) (hε := hε)

theorem paper_bounded {a k : ℝ} (ha : 0 < a) (hc : Continuous (PipeWeight.weight a k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, PipeWeight.weight a k x ≤ B := by
  apply bounded (a := a) (k := k) (ha := ha) (hc := hc)

theorem paper_relative {a k j δ ε : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      0 < diag (PipeWeight.weight a k) L δ q ∧
      |cross (PipeWeight.weight a k) L δ q| / diag (PipeWeight.weight a k) L δ q < ε := by
  apply relative (a := a) (k := k) (j := j) (δ := δ) (ε := ε) (ha := ha) (hk := hk) (hj := hj)
    (cut := cut) (hd := hd) (hε := hε)

end
end Cavity.Separation
end

/-! ## Frequency -/

section

namespace Cavity.PipeWeight
open Series Real Filter
open scoped Topology

theorem paper_sector_bounds {t : ℝ} (ht : 0 ≤ t) :
    √t * family 1 t ≤ family 0 t ∧ family 0 t ≤ (√t+1) * family 1 t := by
  apply sector_bounds (t := t) (ht := ht)

theorem paper_energy_decomposition (a k z : ℝ) :
    energy a k z = family 0 (arg a k z) * family 1 (arg a k z) +
      (k*a/2)^2 * trans (arg a k z) := by
  apply energy_decomposition (a := a) (k := k) (z := z)

theorem paper_high_bounds {a k z : ℝ} (ht : 0 < arg a k z) :
    let s := √(arg a k z)
    π*a^2 * (1 - 1/s) ≤ s * weight a k z ∧
    s * weight a k z ≤ π*a^2 * (1 + (k*a/2)^2 / s) := by
  apply high_bounds (a := a) (k := k) (z := z) (ht := ht)

theorem paper_growth {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => √(arg a k z) / z) atTop (𝓝 (a/2)) := by
  apply growth (a := a) (ha := ha) (k := k)

theorem paper_high_frequency {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => z * weight a k z) atTop (𝓝 (2 * π * a)) := by
  apply high_frequency (a := a) (ha := ha) (k := k)

theorem paper_high_negative {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => -z * weight a k z) atBot (𝓝 (2 * π * a)) := by
  apply high_negative (a := a) (ha := ha) (k := k)

end Cavity.PipeWeight
end

/-! ## Collar -/

section

namespace Cavity.Collar
open PipeEnergy MeasureTheory Set Filter Real Inductance
open scoped RealInnerProductSpace Topology
noncomputable section

theorem paper_flat {b a r : ℝ} (hab : b < a) (hr : r ≤ b) :
    cutoff b a =ᶠ[𝓝 r] fun _ => 1 := by
  apply flat (b := b) (a := a) (r := r) (hab := hab) (hr := hr)

theorem paper_outer {b a r : ℝ} (hab : b < a) (hr : a ≤ r) :
    cutoff b a =ᶠ[𝓝 r] fun _ => 0 := by
  apply outer (b := b) (a := a) (r := r) (hab := hab) (hr := hr)

theorem paper_lipschitz (a b : ℝ)
    (_gap : b < a) : ∃ K, LipschitzWith K (cutoff b a) := by
  apply lipschitz (a := a) (b := b)

theorem paper_supported (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    current dip b r θ - current dip c r θ = 0 ∧
    (fun s => potential dip μ b a s θ - potential dip μ c a s θ) =ᶠ[𝓝 r] fun _ => 0 := by
  apply supported (dip := dip) (b := b) (c := c) (a := a) (r := r) (μ := μ) (θ := θ) (hb := hb)
    (hbc := hbc) (hca := hca) (hr := hr)

theorem paper_supported_derivative (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    HasDerivAt (fun s => potential dip μ b a s θ - potential dip μ c a s θ) 0 r := by
  apply supported_derivative (dip := dip) (b := b) (c := c) (a := a) (r := r) (μ := μ) (θ := θ)
    (hb := hb) (hbc := hbc) (hca := hca) (hr := hr)

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
  {V W H K P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

theorem paper_localized {C : V →ₗ[ℝ] H} {D : W →ₗ[ℝ] K}
    (E : CurlExtension C D) (R : W →ₗ[ℝ] V) (d : V) (F : W)
    (dip : Bool) {b c a : ℝ} (μ : ℝ) (hb : 0 < b) (hbc : b < c) (hca : c < a)
    (r θ : X → ℝ) (axial : W → X → ℝ) (curl : W → X → P)
    (pair : ∀ B, ⟪D (E.extend d),D B⟫ = ∫ x, ⟪curl (E.extend d) x,curl B x⟫ ∂ν)
    (src : ∀ B, ⟪F,B⟫ = ∫ x,
      (current dip b (r x) (θ x) - current dip c (r x) (θ x)) * axial B x ∂ν)
    (locality : ∀ᵐ x ∂ν, ((fun t => potential dip μ b a t (θ x) -
      potential dip μ c a t (θ x)) =ᶠ[𝓝 (r x)] fun _ => 0) → curl (E.extend d) x = 0)
    (restrict : ∀ B, ∀ᵐ x ∂ν,
      axial (E.extend (R B)) x = cutoff c a (r x) * axial B x ∧
      (HasDerivAt (cutoff c a) 0 (r x) →
        curl (E.extend (R B)) x = cutoff c a (r x) • curl B x))
    (_curlInt : ∀ B, Integrable (fun x => ⟪curl (E.extend d) x,curl B x⟫) ν)
    (_sourceInt : ∀ B, Integrable (fun x =>
      (current dip b (r x) (θ x) - current dip c (r x) (θ x)) * axial B x) ν) :
    E.Localized R d F := by
  apply localized (C := C) (D := D) (E := E) (R := R) (d := d) (F := F) (dip := dip) (b := b)
    (c := c) (a := a) (μ := μ) (hb := hb) (hbc := hbc) (hca := hca) (r := r) (θ := θ)
    (axial := axial) (curl := curl) (pair := pair) (src := src) (locality := locality)
    (restrict := restrict)

end
end Cavity.Collar
end

/-! ## Form -/

section

namespace Cavity.Form
open LinearPMap Module
open scoped InnerProductSpace ComplexConjugate
section Test
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem paper_weak_green (test : Set (E × F)) (e : E) (h : F) (ce : F) (ch : E)
    (pec : (e,ce) ∈ closure test)
    (weak : ∀ t ∈ test, ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ) :
    ⟪ce,h⟫_ℂ = ⟪e,ch⟫_ℂ := by
  apply weak_green (test := test) (e := e) (h := h) (ce := ce) (ch := ch) (pec := pec)
    (weak := weak)

theorem paper_weak_balance (test : Set (E × F)) (e : E) (h : F) (ce : F) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (hne : e ≠ 0 ∨ h ≠ 0)
    (pec : (e,ce) ∈ closure test)
    (weak : ∀ t ∈ test, ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ)
    (faraday : ce = (Complex.I * ω) • h) (ampere : ch = -(Complex.I * ω) • e) :
    ‖e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 ∧
    ‖h‖ ^ 2 / 4 = ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 4) / 2 ∧ 0 < ‖h‖ ^ 2 / 4 := by
  apply weak_balance (test := test) (e := e) (h := h) (ce := ce) (ch := ch) (ω := ω) (hw := hw)
    (hne := hne) (pec := pec) (weak := weak) (faraday := faraday) (ampere := ampere)

end Test
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem paper_dual_injective (J : V →L[ℂ] E) (hd : DenseRange J) (g : E)
    (hg : J.adjoint g = 0) : g = 0 := by
  apply dual_injective (J := J) (hd := hd) (g := g) (hg := hg)

theorem paper_from_graph {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : V →L[ℂ] E) (C : V →L[ℂ] F) (hd : DenseRange J)
    (graph : ∀ u v : V, ⟪u,v⟫_ℂ = ⟪J u,J v⟫_ℂ + ⟪C u,C v⟫_ℂ)
    (A : E →ₗ.[ℂ] E) (lift : A.domain →ₗ[ℂ] V) (incl : ∀ u, J (lift u) = (u:E))
    (form : ∀ u v, ⟪A u,J v⟫_ℂ = ⟪C (lift u),C v⟫_ℂ)
    (domain : ∀ u : V, ∀ y : E, (∀ v : V, ⟪y,J v⟫_ℂ = ⟪C u,C v⟫_ℂ) →
      ∃ x : A.domain, (x:E) = J u ∧ A x = y) :
    IsSelfAdjoint A ∧ (∀ x : A.domain, 0 ≤ (⟪A x,(x:E)⟫_ℂ).re) ∧
      (∀ x : A.domain, A x = 0 ↔ C (lift x) = 0) ∧
      ∀ g : E, ∃ x : A.domain, (x:E) = J (J.adjoint g) ∧ (x:E) + A x = g := by
  apply from_graph (F := F) (J := J) (C := C) (hd := hd) (graph := graph) (A := A) (lift := lift)
    (incl := incl) (form := form) (domain := domain)

theorem paper_positive_resolvent (J : V →L[ℂ] E) (hd : DenseRange J)
    (hc : IsCompactOperator J) :
    let T := J.comp J.adjoint
    IsCompactOperator T ∧ (∀ x : E, x ≠ 0 → 0 < (⟪x,T x⟫_ℂ).re) ∧
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  apply positive_resolvent (J := J) (hd := hd) (hc := hc)

end Cavity.Form
end

/-! ## Source -/

section

namespace Cavity.Source
open scoped RealInnerProductSpace
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (J : V →L[ℝ] E)

theorem paper_coefficient (z e : E) (q : ℝ)
    (mode : J (J.adjoint e) = (1 / q^2) • e)
    (_mode : 0 < q) :
    ⟪e,J (J.adjoint z)⟫ = ⟪e,z⟫ / q^2 := by
  apply coefficient (z := z) (e := e) (q := q) (mode := mode)

theorem paper_hom_shunt (e : HilbertBasis ℕ ℝ E) (j : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (hc : 0 < c) (he : 0 < ε) (vac : μ * ε * c^2 = 1)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n)
      (2 * ⟪j,μ • J (J.adjoint j)⟫) := by
  apply hom_shunt (e := e) (j := j) (μ := μ) (ε := ε) (c := c) (ω := ω) (hω := hω) (hc := hc)
    (he := he) (vac := vac) (modes := modes)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (C : V →ₗᵢ[ℝ] F)

theorem paper_weak_solution (z : E) (v : V) :
    ⟪C v,C (J.adjoint z)⟫ = ⟪J v,z⟫ := by
  apply weak_solution (z := z) (v := v)

theorem paper_least (z : E) :
    IsLeast {t : ℝ | ∃ H : F, (∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) ∧ t = ‖H‖^2}
      (‖C (J.adjoint z)‖^2) := by
  apply least (z := z)

theorem paper_inverse_moment (e : HilbertBasis ℕ ℝ E) (z : E) (ω : ℕ → ℝ) (c vol : ℝ)
    (hc : 0 < c) (hv : 0 < vol) (hω : ∀ n, 0 < ω n) (hz : ‖z‖^2 = vol)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol) 1 ∧
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol / ω n ^ 2) (‖C (J.adjoint z)‖^2 / (c^2 * vol)) := by
  apply inverse_moment (e := e) (z := z) (ω := ω) (c := c) (vol := vol) (hc := hc) (hv := hv)
    (hω := hω) (hz := hz) (modes := modes)

theorem paper_split (z : E) (H : F) (K G M : Submodule ℝ F)
    [G.HasOrthogonalProjection] [M.HasOrthogonalProjection]
    (kernel : ∀ y, y ∈ K ↔ ∀ v, ⟪C v,y⟫ = 0)
    (grad : G ≤ K) (harm : M = K ⊓ Gᗮ)
    (source : ∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) :
    H = C (J.adjoint z) + G.starProjection H + M.starProjection H ∧
    ‖H‖^2 = ‖C (J.adjoint z)‖^2 + ‖G.starProjection H‖^2 + ‖M.starProjection H‖^2 := by
  apply split (z := z) (H := H) (K := K) (G := G) (M := M) (kernel := kernel) (grad := grad)
    (harm := harm) (source := source)

theorem paper_geometric (e : HilbertBasis ℕ ℝ E) (z : E) (ω : ℕ → ℝ) (c vol Izz : ℝ)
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
  apply geometric (e := e) (z := z) (ω := ω) (c := c) (vol := vol) (Izz := Izz) (hc := hc)
    (hv := hv) (hω := hω) (hz := hz) (modes := modes) (H := H) (K := K) (G := G) (M := M)
    (kernel := kernel) (grad := grad) (harm := harm) (source := source) (inertia := inertia)

end Cavity.Source
end

/-! ## Torus -/

section

open MeasureTheory UnitAddTorus
namespace Cavity.Torus
noncomputable section

theorem paper_unit_twist (ψ : ℝ) (x : Plane) : ‖twist ψ x‖ = 1 := by
  apply unit_twist (ψ := ψ) (x := x)

theorem paper_monomial (n : Fin 2 → ℤ) (x : Plane) :
    mFourier (-n) x = Complex.exp (-Complex.I *
      (2 * Real.pi * n 0 * coordinate x 0 + 2 * Real.pi * n 1 * coordinate x 1 : ℝ)) := by
  apply monomial (n := n) (x := x)

theorem paper_integral_coeff (ψ L : ℝ) (hL : L ≠ 0) (i : Index) (f : Plane → ℂ)
    (_fiber : Integrable f average) :
    coeff ψ i f = ∫ x, f x * Complex.exp (-Complex.I *
      ((i.1 : ℝ) * angle x + axial ψ L i * height L x : ℝ)) ∂average := by
  apply integral_coeff (ψ := ψ) (L := L) (hL := hL) (i := i) (f := f)

theorem paper_coefficient_eq (L : ℝ) (hL : L ≠ 0) (anti : Bool) (i : Index) (f : Plane → ℂ)
    (_fiber : Integrable f average) :
    coeff (if anti then Real.pi else 0) i f =
      Floquet.coefficient average angle (height L) L anti i f := by
  apply coefficient_eq (L := L) (hL := hL) (anti := anti) (i := i) (f := f)

theorem paper_parseval (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    HasSum (fun i => ‖coeff ψ i f‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂average) := by
  apply parseval (ψ := ψ) (f := f) (hf := hf)

variable {R : Type*} [MeasurableSpace R] (ρ : Measure R)

theorem paper_nonneg (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (i : Index)
    [SFinite ρ] (_energy : finite ρ f) :
    0 ≤ modes ρ ψ f i := by
  apply nonneg (ψ := ψ) (f := f) (i := i)

theorem paper_measurable_density (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) :
    AEStronglyMeasurable (density ψ f i) ρ := by
  apply measurable_density (ψ := ψ) (f := f) (hf := hf) (i := i)

theorem paper_fiber [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (hf : finite ρ f) :
    Integrable (fun p : R × Plane => ∑ j : Fin 3, ‖f p.1 j p.2‖ ^ 2) (ρ.prod average) ∧
    ∀ᵐ r ∂ρ, HasSum (fun i => density ψ f i r)
      (∫ x, ∑ j : Fin 3, ‖f r j x‖ ^ 2 ∂average) := by
  apply fiber (ψ := ψ) (f := f) (hf := hf)

theorem paper_integrable_density [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) : Integrable (density ψ f i) ρ := by
  apply integrable_density (ψ := ψ) (f := f) (hf := hf) (i := i)

theorem paper_integrated [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) : HasSum (modes ρ ψ f) (energy ρ f) := by
  apply integrated (ψ := ψ) (f := f) (hf := hf)

theorem paper_real_modes (L : ℝ) (hL : L ≠ 0) (anti : Bool) (f : R → Fin 3 → Plane → ℂ)
    [SFinite ρ] (_energy : finite ρ f) :
    modes ρ (if anti then Real.pi else 0) f =
      Floquet.harmonic average ρ angle (height L) L anti f := by
  apply real_modes (L := L) (hL := hL) (anti := anti) (f := f)

theorem paper_expansion (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    ∃ g : Lp ℂ 2 average, g =ᵐ[average] (fun x => twist ψ x * f x) ∧
      HasSum (fun i => coeff ψ i f • mFourierLp 2 ((finTwoArrowEquiv ℤ).symm i)) g := by
  apply expansion (ψ := ψ) (f := f) (hf := hf)

theorem paper_phase_selection {ψ : ℝ} (lo : -Real.pi < ψ) (hi : ψ ≤ Real.pi)
    (x y : ℝ) (nx : x ≠ 0)
    (bloch : (y:ℂ) = Complex.exp (ψ * Complex.I) * (x:ℂ)) :
    ψ = 0 ∨ ψ = Real.pi := by
  apply phase_selection (ψ := ψ) (lo := lo) (hi := hi) (x := x) (y := y) (nx := nx) (bloch := bloch)

theorem paper_paired (ψ L : ℝ) (hL : L ≠ 0) (hψ : ψ = 0 ∨ ψ = Real.pi)
    (f : R → Fin 3 → Plane → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hf : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, f r j x = b * star (f r j x))
    [SFinite ρ] (_energy : finite ρ f) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      ∀ i, modes ρ ψ f (partner anti i) = modes ρ ψ f i := by
  apply paired (ψ := ψ) (L := L) (hL := hL) (hψ := hψ) (f := f) (b := b) (hb := hb) (hf := hf)

theorem paper_floor [SFinite ρ] (σ : Measure R) [SFinite σ] (ψ : ℝ)
    (e h : R → Fin 3 → Plane → ℂ) (he : finite ρ e) (hh : finite σ h)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : energy ρ e + u = energy σ h + v) (s : Set Index) :
    2 * max (∑' i : s, modes ρ ψ e i) (∑' i : s, modes σ ψ h i) ≤
      2 * max (energy ρ e) (energy σ h) ∧
    2 * max (energy ρ e) (energy σ h) ≤ (energy ρ e + u) + (energy σ h + v) := by
  apply floor (σ := σ) (ψ := ψ) (e := e) (h := h) (he := he) (hh := hh) (u := u) (v := v) (hu := hu)
    (hv := hv) (eq := eq) (s := s)

end
end Cavity.Torus
end

/-! ## Cylinder -/

section

open MeasureTheory Set
namespace Cavity.Cylinder
open Torus Classification
noncomputable section

theorem paper_inside (ε L a : ℝ)
    (_positive : 0 < ε ∧ 0 < L ∧ 0 < a) : ∀ᵐ r ∂radial ε L a, r ∈ Ioo 0 a := by
  apply inside (ε := ε) (L := L) (a := a)

theorem paper_integral_radial {ε L a : ℝ} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (g : ℝ → ℝ)
    (_integral : Integrable g (radial ε L a)) :
    (∫ r, g r ∂radial ε L a) =
      ε * Real.pi * L / 2 * ∫ r in (0:ℝ)..a, g r * r := by
  apply integral_radial (ε := ε) (L := L) (a := a) (he := he) (hl := hl) (ha := ha) (g := g)

theorem paper_quadratures (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) (j : Fin 3)
    (_fiber : Integrable (f r j) average) :
    ‖cosine ψ n f r j‖ ^ 2 + ‖sine ψ n f r j‖ ^ 2 =
    2 * (‖coeff ψ (1,n) (f r j)‖ ^ 2 + ‖coeff ψ (-1,n) (f r j)‖ ^ 2) := by
  apply quadratures (ψ := ψ) (n := n) (f := f) (r := r) (j := j)

theorem paper_both (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ)
    (_fibers : ∀ j, Integrable (f r j) average) :
    polarized ψ n f false r + polarized ψ n f true r =
      2 * (density ψ f (1,n) r + density ψ f (-1,n) r) := by
  apply both (ψ := ψ) (n := n) (f := f) (r := r)

theorem paper_polarized_energy {a k ψ : ℝ} {n : ℤ} {e h : Field}
    {p : System a (Complex.I * k)} (hk : 0 < k) (rep : Represents ψ n e h p)
    {r : ℝ} (hr : r ∈ Ioo 0 a)
    (_fields : ∀ s ∈ Ioo 0 a, ∀ j, Integrable (e s j) average ∧ Integrable (h s j) average) :
    Real.pi * polarized ψ n e false r = Dipole.angular k r (p.er 0) (p.er 0 - p.hp 0) ∧
    Real.pi * polarized ψ n h true r = Dipole.angular k r (p.hp 0) (p.er 0 - p.hp 0) := by
  apply polarized_energy (a := a) (k := k) (ψ := ψ) (n := n) (e := e) (h := h) (p := p) (hk := hk)
    (rep := rep) (r := r) (hr := hr)

theorem paper_budget {ε L a k ψ : ℝ} (n : ℤ) (f : Field) (mag : Bool)
    (w P : ℂ) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hf : Torus.finite (radial ε L a) f)
    (eq : ∀ r ∈ Ioo 0 a, Real.pi * polarized ψ n f mag r = Dipole.angular k r w P)
    (_fibers : ∀ r ∈ Ioo 0 a, ∀ j, Integrable (f r j) average) :
    Dipole.bore ε L k a w P ≤
      modes (radial ε L a) ψ f (1,n) + modes (radial ε L a) ψ f (-1,n) := by
  apply budget (ε := ε) (L := L) (a := a) (k := k) (ψ := ψ) (n := n) (f := f) (mag := mag) (w := w)
    (P := P) (he := he) (hl := hl) (ha := ha) (hf := hf) (eq := eq)

theorem paper_backward {L ψ : ℝ} {e h : Field} {ρ : Measure ℝ} (hl : 0 < L)
    (hs : Standing ρ ψ e h)
    [SFinite ρ] (_energy : Torus.finite ρ e ∧ Torus.finite ρ h) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      (∀ i, modes ρ ψ e (partner anti i) = modes ρ ψ e i) ∧
      (∀ i, modes ρ ψ h (partner anti i) = modes ρ ψ h i) := by
  apply backward (L := L) (ψ := ψ) (e := e) (h := h) (ρ := ρ) (hl := hl) (hs := hs)

theorem paper_dipole {ε L a k η ω ψ : ℝ} {n : ℤ} (standing : Bool)
    (e h : Field) (p : System a (Complex.I * k)) (u v : ℝ)
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hη : 0 < η)
    (hω : 0 < ω) (vac : ω * ε = k / η) (sync : axial ψ L (0,n) = k)
    (ef : Torus.finite (radial ε L a) e) (hf : Torus.finite (radial ε L a) h)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : energy (radial ε L a) e + u = energy (radial ε L a) h + v)
    (pos : 0 < energy (radial ε L a) e + u)
    (hs : standing = true → Standing (radial ε L a) ψ e h)
    (rep : Represents ψ n e h p)
    (_fibers : ∀ r ∈ Ioo 0 a, ∀ j, Integrable (e r j) average ∧ Integrable (h r j) average) :
    let U := (energy (radial ε L a) e + u) + (energy (radial ε L a) h + v)
    let E := p.er 0 - p.hp 0
    let s := p.er 0 + p.hp 0
    let V := (L:ℂ) * E
    1 / wave standing * (Real.pi * (k*a)^2 / (η*(k*L))) *
        Dipole.bracket (k*a) L E s V ≤ ω * U ∧
    ‖V‖^2 / (ω * U) ≤ Dipole.ceiling (wave standing) η (k*L) (k*a) 12 ∧
    (p.hp 0 = 0 ∨ p.er 0 = 0 →
      ‖V‖^2 / (ω * U) ≤ Dipole.ceiling (wave standing) η (k*L) (k*a) 48) := by
  apply dipole (ε := ε) (L := L) (a := a) (k := k) (η := η) (ω := ω) (ψ := ψ) (n := n)
    (standing := standing) (e := e) (h := h) (p := p) (u := u) (v := v) (he := he) (hl := hl)
    (ha := ha) (hk := hk) (hη := hη) (hω := hω) (vac := vac) (sync := sync) (ef := ef) (hf := hf)
    (hu := hu) (hv := hv) (eq := eq) (pos := pos) (hs := hs) (rep := rep)

end
end Cavity.Cylinder
end

/-! ## Operator -/

section

namespace Cavity.Operator
open LinearPMap Module
open scoped InnerProductSpace ComplexConjugate
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem paper_self_adjoint (A : E →ₗ.[ℂ] E) (C : A.domain →ₗ[ℂ] F)
    (dense : Dense (A.domain : Set E))
    (form : ∀ x y : A.domain, ⟪A x,(y : E)⟫_ℂ = ⟪C x,C y⟫_ℂ)
    (solve : ∀ f : E, ∃ u : A.domain, ∀ v : A.domain,
      ⟪(u:E),(v:E)⟫_ℂ + ⟪C u,C v⟫_ℂ = ⟪f,(v:E)⟫_ℂ) :
    IsSelfAdjoint A ∧ (∀ x : A.domain, 0 ≤ (⟪A x,(x:E)⟫_ℂ).re) ∧
      ∀ x : A.domain, A x = 0 ↔ C x = 0 := by
  apply self_adjoint (A := A) (C := C) (dense := dense) (form := form) (solve := solve)

omit [CompleteSpace E] in
theorem paper_split_kernel (K G : Submodule ℂ E) [G.HasOrthogonalProjection] (incl : G ≤ K) :
    K = G ⊔ (K ⊓ Gᗮ) ∧ Disjoint G (K ⊓ Gᗮ) := by
  apply split_kernel (K := K) (G := G) (incl := incl)

theorem paper_compact_inverse (T : E →L[ℂ] E) (curl : E → F)
    (green : ∀ x y : E, ⟪x,T y⟫_ℂ = ⟪curl x,curl y⟫_ℂ)
    (compact : IsCompactOperator T) :
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  apply compact_inverse (T := T) (curl := curl) (green := green) (compact := compact)

end Cavity.Operator
end

/-! ## Green -/

section

namespace Cavity
open scoped InnerProductSpace ComplexConjugate
section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem paper_equipartition (e : E) (h : H) (ce : H) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (hne : e ≠ 0 ∨ h ≠ 0)
    (faraday : ce = (Complex.I * ω) • h)
    (ampere : ch = -(Complex.I * ω) • e)
    (green : ⟪ce, h⟫_ℂ = ⟪e, ch⟫_ℂ) :
    ‖e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 ∧
    ‖h‖ ^ 2 / 4 = ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 4) / 2 ∧ 0 < ‖h‖ ^ 2 / 4 := by
  apply equipartition (e := e) (h := h) (ce := ce) (ch := ch) (ω := ω) (hw := hw) (hne := hne)
    (faraday := faraday) (ampere := ampere) (green := green)

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] in
theorem paper_wall_positive {W : Type*} [NormedAddCommGroup W] (e : E) (h : H)
    (tangential : W) (hne : e ≠ 0 ∨ h ≠ 0)
    (extension : tangential = 0 → e = 0 ∧ h = 0) :
    0 < ‖tangential‖ ^ 2 := by
  apply wall_positive (W := W) (e := e) (h := h) (tangential := tangential) (hne := hne)
    (extension := extension)

theorem paper_source_orthogonal (z : E) (potential : H)
    (kernel : Submodule ℂ E) (curl : E → H)
    (zeroCurl : ∀ v ∈ kernel, curl v = 0)
    (green : ∀ v ∈ kernel, ⟪v,z⟫_ℂ = ⟪curl v,potential⟫_ℂ) :
    z ∈ kernelᗮ := by
  apply source_orthogonal (z := z) (potential := potential) (kernel := kernel) (curl := curl)
    (zeroCurl := zeroCurl) (green := green)

end
end Cavity
end

/-! ## Projection -/

section

namespace Cavity

theorem paper_partner_negates (i : Index) (anti : Bool) (period : ℝ)
    (_period : 0 < period) :
    axial (if anti then Real.pi else 0) period (partner anti i) =
      - axial (if anti then Real.pi else 0) period i := by
  apply partner_negates (i := i) (anti := anti) (period := period)

theorem paper_projected (m : Cell) (s : Set Index) :
    m.energy = 2 * max m.electric.total m.magnetic.total ∧
    2 * max m.electric.bore m.magnetic.bore ≤ m.energy ∧
    2 * max (∑' i : s, m.electric.mode i) (∑' i : s, m.magnetic.mode i) ≤
      2 * max m.electric.bore m.magnetic.bore := by
  apply projected (m := m) (s := s)

theorem paper_doubled (m : Cell) (i : Index) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0)
    (he : m.electric.mode (partner anti i) = m.electric.mode i)
    (hh : m.magnetic.mode (partner anti i) = m.magnetic.mode i) :
    4 * max (m.electric.mode i) (m.magnetic.mode i) ≤ m.energy := by
  apply doubled (m := m) (i := i) (anti := anti) (period := period) (hk := hk) (he := he) (hh := hh)

end Cavity
end

/-! ## Floquet -/

section

open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.Floquet
noncomputable section
variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
  (μ : Measure X) (ρ : Measure R) (angle z : X → ℝ)

theorem paper_conjugate (period : ℝ) (anti : Bool) (i : Index) (f : X → ℂ)
    (b : ℂ) (hf : ∀ᵐ x ∂μ, f x = b * conj (f x))
    (_period : 0 < period)
    (_kernelInt : ∀ j, Integrable (fun x => f x * kernel angle z period anti j x) μ) :
    coefficient μ angle z period anti (partner anti i) f =
      b * conj (coefficient μ angle z period anti i f) := by
  apply conjugate (period := period) (anti := anti) (i := i) (f := f) (b := b) (hf := hf)

theorem paper_standing (period : ℝ) (anti : Bool) (i : Index) (m : Cell)
    (e h : R → Fin 3 → X → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0)
    (he : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂μ, e r j x = b * conj (e r j x))
    (hh : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂μ, h r j x = -b * conj (h r j x))
    (ρh : Measure R) (hac : ρh ≪ ρ)
    (ue : m.electric.mode = harmonic μ ρ angle z period anti e)
    (uh : m.magnetic.mode = harmonic μ ρh angle z period anti h)
    (_period : 0 < period)
    (_electric : ∀ j, Integrable
      (fun r => ∑ i, ‖coefficient μ angle z period anti j (e r i)‖ ^ 2) ρ)
    (_magnetic : ∀ j, Integrable
      (fun r => ∑ i, ‖coefficient μ angle z period anti j (h r i)‖ ^ 2) ρh)
    (_eSlices : ∀ᵐ r ∂ρ, ∀ i j, Integrable (fun x => e r i x * kernel angle z period anti j x) μ)
    (_hSlices : ∀ᵐ r ∂ρh, ∀ i j, Integrable (fun x => h r i x * kernel angle z period anti j x) μ) :
    4 * max (m.electric.mode i) (m.magnetic.mode i) ≤ m.energy := by
  apply standing (period := period) (anti := anti) (i := i) (m := m) (e := e) (h := h) (b := b)
    (hb := hb) (hk := hk) (he := he) (hh := hh) (ρh := ρh) (hac := hac) (ue := ue) (uh := uh)

end
end Cavity.Floquet
end

/-! ## Stress -/

section

namespace Cavity.Stress
noncomputable section
open scoped ComplexConjugate
variable {ε μ ω : ℝ} {g : Real3} {E H : Field3} {dE dH : Deriv3}

theorem paper_stress_divergence (h : MaxwellAt ε μ ω g E H dE dH) (i : Fin 3) :
    tensorDiv (dStress ε μ g E H dE dH) i = -(g i * absSq E) / 4 := by
  apply stress_divergence (h := h) (i := i)

theorem paper_multiplier_divergence (h : MaxwellAt ε μ ω g E H dE dH)
    (X : Real3) (J : Tensor3) :
    fluxDiv (stress ε μ E H) (dStress ε μ g E H dE dH) X J =
      contract (stress ε μ E H) J - (∑ i, X i * g i) * absSq E / 4 := by
  apply multiplier_divergence (h := h) (X := X) (J := J)

theorem paper_radial_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) radialJacobian =
      (ε * absSq E + μ * absSq H) / 4 := by
  apply radial_contraction (ε := ε) (μ := μ) (E := E) (H := H)

theorem paper_cylindrical_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) cylindricalJacobian =
      (ε * Complex.normSq (E 2) + μ * Complex.normSq (H 2)) / 2 := by
  apply cylindrical_contraction (ε := ε) (μ := μ) (E := E) (H := H)

theorem paper_slab_contraction (ε μ : ℝ) (e h : ℂ) :
    -4 * stress ε μ ![0,0,e] ![0,h,0] 0 0 =
      ε * Complex.normSq e + μ * Complex.normSq h := by
  apply slab_contraction (ε := ε) (μ := μ) (e := e) (h := h)

end
end Cavity.Stress
end

/-! ## Jump -/

section

namespace Cavity.Jump
open scoped ComplexConjugate
open MeasureTheory
noncomputable section

theorem paper_pec_traction (ε μ : ℝ) (en : ℂ) (h : Tangent) :
    traction ε μ (frame 0 en) (frame h 0) =
      normalVec ((ε * ‖en‖ ^ 2 - μ * tanSq h) / 4) := by
  apply pec_traction (ε := ε) (μ := μ) (en := en) (h := h)

theorem paper_jump_eq {εi εo : ℝ} (hi : 0 < εi) (ho : 0 < εo)
    (μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) :
    jump εi εo μ e D H =
      normalVec (-((εi - εo) / 4) * (tanSq e + ‖D‖ ^ 2 / (εi * εo))) := by
  apply jump_eq (εi := εi) (εo := εo) (hi := hi) (ho := ho) (μ := μ) (e := e) (D := D) (H := H)

variable {α : Type*} [MeasurableSpace α] (σ : Measure α)

theorem paper_integral_end_flux_cancel (ε : α → ℝ) (μ : ℝ) (X : α → RealVec)
    (E H : α → FieldVec) (u : α → ℂ) (hu : ∀ᵐ x ∂σ, ‖u x‖ = 1)
    (_flux : Integrable
      (fun x => flux (X x) (traction (ε x) μ (E x) (H x))) σ) :
    (∫ x, flux (X x) (traction (ε x) μ
      (phase (u x) (E x)) (phase (u x) (H x))) ∂σ) -
    (∫ x, flux (X x) (traction (ε x) μ (E x) (H x)) ∂σ) = 0 := by
  apply integral_end_flux_cancel (ε := ε) (μ := μ) (X := X) (E := E) (H := H) (u := u) (hu := hu)

end
end Cavity.Jump
end

/-! ## Rellich -/

section

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump
noncomputable section
variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)

theorem paper_multiplier (r : Regular v wall layer ends) :
    surfaceStress wall v.mu + interfaceStress layer - (∫ x, grading v x ∂v.vol) =
      -4 * (∫ x, density v x ∂v.vol) := by
  apply multiplier (r := r)

theorem paper_radial (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian) :
    surfaceStress wall v.mu + interfaceStress layer - (∫ x, grading v x ∂v.vol) =
      4 * stored v := by
  apply radial (r := r) (jac := jac)

theorem paper_cylindrical (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (empty : interfaceStress layer = 0)
    (hom : ∀ᵐ x ∂v.vol, v.g x = 0) :
    surfaceStress wall v.mu = 2 * longitudinal v := by
  apply cylindrical (r := r) (jac := jac) (empty := empty) (hom := hom)

end
end Cavity.Rellich
end

/-! ## Series -/

section

namespace Cavity.Series
open Set Filter
open scoped Topology
noncomputable section

theorem paper_derivative (m : ℕ) (t : ℝ) :
    HasDerivAt (family m) (family (m+1) t) t := by
  apply derivative (m := m) (t := t)

theorem paper_recurrence (t : ℝ) :
    family 0 t = family 1 t + t * family 2 t := by
  apply recurrence (t := t)

theorem paper_ordinary : Shapes.BesselData (first (-1)) (second (-1)) := by
  apply ordinary

theorem paper_construction : ∃ p : Bessel.Pair, p.I₀ = first 1 ∧ p.I₁ = second 1 ∧
    Nonempty p.Taylor := by
  apply construction

theorem paper_modified_lommel {x : ℝ} (hx : 0 < x) :
    2 / x^2 * (∫ t in (0:ℝ)..x, t * first 1 t ^ 2) =
      first 1 x ^ 2 - second 1 x ^ 2 ∧
    2 / x^2 * (∫ t in (0:ℝ)..x, t * second 1 t ^ 2) =
      second 1 x ^ 2 - first 1 x ^ 2 + 2 / x * first 1 x * second 1 x := by
  apply modified_lommel (x := x) (hx := hx)

theorem paper_capacitive (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    eFactor ka x - hFactor ka x = 2 / x * first 1 x * second 1 x ∧
    0 < eFactor ka x - hFactor ka x := by
  apply capacitive (ka := ka) (x := x) (hx := hx)

theorem paper_light_line (ka : ℝ) :
    Tendsto (fun β => eFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (1 + ka^2/8)) ∧
    Tendsto (fun β => hFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (ka^2/8)) ∧
    Tendsto (fun β => eFactor ka (argument ka β) - hFactor ka (argument ka β))
      (𝓝[<] 1) (𝓝 1) := by
  apply light_line (ka := ka)

theorem paper_disk {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) (hn : second (-1) j ≠ 0) :
    Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 := by
  apply disk (j := j) (hj := hj) (hz := hz) (hn := hn)

end
end Cavity.Series
end

/-! ## Monopole -/

section

namespace Cavity.Monopole
open Radial Set
noncomputable section

theorem paper_complex_solution {d a : ℝ} (e w : ℝ → ℂ)
    (he : ContinuousOn e (Icc 0 a)) (hw : ContinuousOn w (Icc 0 a))
    (de : ∀ r ∈ Ioo 0 a, HasDerivAt e ((d:ℂ) * w r) r)
    (dw : ∀ r ∈ Ioo 0 a, HasDerivAt (fun x : ℝ => (x:ℂ) * w x) ((r:ℂ) * e r) r)
    (hn : ∀ r ∈ Icc 0 a, u d r ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) (hp : 0 < r) :
    e r = e 0 * u d r ∧ w r = e 0 * v d r := by
  apply complex_solution (d := d) (a := a) (e := e) (w := w) (he := he) (hw := hw) (de := de)
    (dw := dw) (hn := hn) (r := r) (hr := hr) (hp := hp)

theorem paper_positive {d : ℝ} (hd : 0 ≤ d) (r : ℝ) : u d r ≠ 0 := by
  apply positive (d := d) (hd := hd) (r := r)

namespace Sector
variable {a k z : ℝ} (s : Sector a k z)

theorem paper_reduction (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = -(Complex.I * z) * s.magnetic r ∧
    s.hp r = -(Complex.I * k) * s.magnetic r ∧
    HasDerivAt s.ez (((z^2-k^2:ℝ):ℂ) * s.magnetic r) r ∧
    HasDerivAt (fun x : ℝ => (x:ℂ) * s.magnetic x) ((r:ℂ) * s.ez r) r := by
  apply reduction (hk := hk) (r := r) (hr := hr)

theorem paper_profiles (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    s.ez r = s.ez 0 * u (z^2-k^2) r ∧
    s.er r = -(Complex.I * z) * (s.ez 0 * v (z^2-k^2) r) ∧
    s.hp r = -(Complex.I * k) * (s.ez 0 * v (z^2-k^2) r) := by
  apply profiles (hk := hk) (r := r) (hr := hr) (hn := hn)

theorem paper_norms (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    ‖s.ez r‖^2 = ‖s.ez 0‖^2 * u (z^2-k^2) r ^ 2 ∧
    ‖s.er r‖^2 = z^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 ∧
    ‖s.hp r‖^2 = k^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 := by
  apply norms (hk := hk) (r := r) (hr := hr) (hn := hn)

end Sector
open Torus MeasureTheory

theorem paper_weight {a k z ψ : ℝ} {n : ℤ} {e : Cylinder.Field} {tm te : Sector a k z}
    (hk : 0 < k) (rep : Projects ψ n e tm te) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    density ψ e (0,n) r * r =
      ‖tm.ez 0‖^2 * (r * u (z^2-k^2) r ^ 2) +
      (z^2 * ‖tm.ez 0‖^2 + k^2 * ‖te.ez 0‖^2) * (r * v (z^2-k^2) r ^ 2) := by
  apply weight (a := a) (k := k) (z := z) (ψ := ψ) (n := n) (e := e) (tm := tm) (te := te)
    (hk := hk) (rep := rep) (r := r) (hr := hr) (hn := hn)

theorem paper_energy_split {ε L a k z ψ : ℝ} {n : ℤ} {e : Cylinder.Field}
    {tm te : Sector a k z} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (rep : Projects ψ n e tm te)
    (hn : ∀ x ∈ Ico 0 a, u (z^2-k^2) x ≠ 0)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    let d := z^2-k^2
    modes (Cylinder.radial ε L a) ψ e (0,n) =
      ε * Real.pi * L / 2 *
      (‖tm.ez 0‖^2 * (∫ r in (0:ℝ)..a, r * u d r ^ 2) +
       (z^2 * ‖tm.ez 0‖^2 + k^2 * ‖te.ez 0‖^2) * ∫ r in (0:ℝ)..a, r * v d r ^ 2) := by
  apply energy_split (ε := ε) (L := L) (a := a) (k := k) (z := z) (ψ := ψ) (n := n) (e := e)
    (tm := tm) (te := te) (he := he) (hl := hl) (ha := ha) (hk := hk) (rep := rep) (hn := hn)

theorem paper_synchronous {ε L a k β ψ : ℝ} {n : ℤ} {e : Cylinder.Field}
    {tm te : Sector a k (k/β)} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) (rep : Projects ψ n e tm te)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    modes (Cylinder.radial ε L a) ψ e (0,n) =
      ε * Real.pi * a^2 * L / 4 *
        (‖tm.ez 0‖^2 * Series.eFactor (k*a) (argument (k*a) β) +
         ‖te.ez 0‖^2 * Series.hFactor (k*a) (argument (k*a) β)) := by
  apply synchronous (ε := ε) (L := L) (a := a) (k := k) (β := β) (ψ := ψ) (n := n) (e := e)
    (tm := tm) (te := te) (he := he) (hl := hl) (ha := ha) (hk := hk) (hb := hb) (hle := hle)
    (rep := rep)

theorem paper_acceleration {ε L a k η ω β ψ : ℝ} {n : ℤ} (standing : Bool)
    (e h : Cylinder.Field) (tm te : Sector a k (k/β)) (ue uh : ℝ)
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hη : 0 < η)
    (hω : 0 < ω) (hb : 0 < β) (hle : β ≤ 1)
    (vac : ε * η * ω = k) (sync : axial ψ L (0,n) = k/β)
    (ef : Torus.finite (Cylinder.radial ε L a) e) (hf : Torus.finite (Cylinder.radial ε L a) h)
    (hu : 0 ≤ ue) (hv : 0 ≤ uh)
    (eq : energy (Cylinder.radial ε L a) e + ue = energy (Cylinder.radial ε L a) h + uh)
    (pos : 0 < energy (Cylinder.radial ε L a) e + ue)
    (hs : standing = true → Cylinder.Standing (Cylinder.radial ε L a) ψ e h)
    (rep : Projects ψ n e tm te)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    let U := (energy (Cylinder.radial ε L a) e + ue) + (energy (Cylinder.radial ε L a) h + uh)
    let V := (L:ℂ) * tm.ez 0
    let RQ := ‖V‖^2 / (ω * U)
    let Φ := Series.eFactor (k*a) (argument (k*a) β)
    let upper := wave standing * (η * (k*L)) / (Real.pi * (k*a)^2 * Φ)
    RQ ≤ upper ∧ RQ / L ≤ wave standing * (η*k) / (Real.pi * (k*a)^2 * Φ) ∧
    (V ≠ 0 → (ue = 0 → V = 0) → RQ < upper) := by
  apply acceleration (ε := ε) (L := L) (a := a) (k := k) (η := η) (ω := ω) (β := β) (ψ := ψ)
    (n := n) (standing := standing) (e := e) (h := h) (tm := tm) (te := te) (ue := ue) (uh := uh)
    (he := he) (hl := hl) (ha := ha) (hk := hk) (hη := hη) (hω := hω) (hb := hb) (hle := hle)
    (vac := vac) (sync := sync) (ef := ef) (hf := hf) (hu := hu) (hv := hv) (eq := eq) (pos := pos)
    (hs := hs) (rep := rep)

end
end Cavity.Monopole
end

/-! ## Radial -/

section

namespace Cavity.Radial
open Series Set PipeWeight
noncomputable section

theorem paper_equations (d r : ℝ) :
    HasDerivAt (u d) (d * v d r) r ∧
    HasDerivAt (fun s => s * v d s) (r * u d r) r := by
  apply equations (d := d) (r := r)

theorem paper_regular_solution {d a : ℝ} (e w : ℝ → ℝ)
    (he : ContinuousOn e (Icc 0 a)) (hw : ContinuousOn w (Icc 0 a))
    (de : ∀ r ∈ Ioo 0 a, HasDerivAt e (d * w r) r)
    (dw : ∀ r ∈ Ioo 0 a, HasDerivAt (fun s => s * w s) (r * e r) r)
    (hn : ∀ r ∈ Icc 0 a, u d r ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    e r = e 0 * u d r ∧ (0 < r → w r = e 0 * v d r) := by
  apply regular_solution (d := d) (a := a) (e := e) (w := w) (he := he) (hw := hw) (de := de)
    (dw := dw) (hn := hn) (r := r) (hr := hr)

theorem paper_long_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * u d r ^ 2) = a^2/2 * long (t d a) := by
  apply long_integral (d := d) (a := a)

theorem paper_trans_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * v d r ^ 2) = a^4/8 * trans (t d a) := by
  apply trans_integral (d := d) (a := a)

theorem paper_weighted_energy (z k a : ℝ) :
    2 * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
         z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2) =
    a^2 * energy a k z := by
  apply weighted_energy (z := z) (k := k) (a := a)

theorem paper_factor_identity {k a z x : ℝ} (h : arg a k z = x^2/4) :
    energy a k z = eFactor (k*a) x ∧
    (k*a/2)^2 * PipeWeight.trans (arg a k z) = hFactor (k*a) x := by
  apply factor_identity (k := k) (a := a) (z := z) (x := x) (h := h)

theorem paper_at_velocity {k a β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    arg a k (k/β) = argument (k*a) β ^ 2 / 4 := by
  apply at_velocity (k := k) (a := a) (β := β) (hb := hb) (hl := hl)

theorem paper_pipe_normalization {a k z : ℝ}
    (_regular : u (z^2-k^2) a ≠ 0) :
    (2 * Real.pi * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
        z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2)) /
        u (z^2-k^2) a ^ 2 = weight a k z := by
  apply pipe_normalization (a := a) (k := k) (z := z)

theorem paper_energy_factors {a k β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    let z := k/β
    let d := z^2-k^2
    2 * ((∫ r in (0:ℝ)..a, r * u d r ^ 2) + z^2 * ∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * eFactor (k*a) (argument (k*a) β) ∧
    2 * k^2 * (∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * hFactor (k*a) (argument (k*a) β) := by
  apply energy_factors (a := a) (k := k) (β := β) (hb := hb) (hl := hl)

theorem paper_shunt (m : Cell) (n : ℤ) (standing : Bool)
    (hp : standing = true → HasPartner m.electric (0,n))
    {L k a β ε η te : ℝ} (A : ℂ)
    (hL : 0 < L) (hk : 0 < k) (ha : 0 < a) (hb : 0 < β) (hl : β ≤ 1)
    (he : 0 < ε) (hη : 0 < η) (hv : ε * η * m.omega = k)
    (hU : 0 < m.energy) (ht : 0 ≤ te)
    (hmode : m.electric.mode (0,n) = ε * Real.pi * L / 2 * ‖A‖ ^ 2 *
      ((∫ r in (0:ℝ)..a, r * u ((k/β)^2-k^2) r ^ 2) +
       (k/β)^2 * ∫ r in (0:ℝ)..a, r * v ((k/β)^2-k^2) r ^ 2) + te) :
    let RQ := ‖(L:ℂ)*A‖^2 / (m.omega * m.energy)
    let factor := eFactor (k*a) (argument (k*a) β)
    RQ ≤ wave standing * (η * (k*L)) / (Real.pi * (k*a)^2 * factor) ∧
    RQ / L ≤ wave standing * (η*k) / (Real.pi * (k*a)^2 * factor) := by
  apply shunt (m := m) (n := n) (standing := standing) (hp := hp) (L := L) (k := k) (a := a)
    (β := β) (ε := ε) (η := η) (te := te) (A := A) (hL := hL) (hk := hk) (ha := ha) (hb := hb)
    (hl := hl) (he := he) (hη := hη) (hv := hv) (hU := hU) (ht := ht) (hmode := hmode)

end
end Cavity.Radial
end

/-! ## Zero -/

section

open Set Filter
open scoped Topology
namespace Cavity.Series

theorem paper_first_root : ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j := by
  apply first_root

theorem paper_simple {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) :
    second (-1) j ≠ 0 := by
  apply simple (j := j) (hj := hj) (hz := hz)

theorem paper_disk_benchmark :
    ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j ∧
      Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 := by
  apply disk_benchmark

end Cavity.Series
end

/-! ## Bessel -/

section

namespace Cavity.Bessel
open Set Filter
open scoped Topology
namespace Pair
variable (p : Pair)

theorem paper_lommel₀ {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * (∫ t in (0 : ℝ)..x, t * p.I₀ t ^ 2) =
      p.I₀ x ^ 2 - p.I₁ x ^ 2 := by
  apply lommel₀ (x := x) (hx := hx)

theorem paper_lommel₁ {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * (∫ t in (0 : ℝ)..x, t * p.I₁ t ^ 2) =
      p.I₁ x ^ 2 - p.I₀ x ^ 2 + 2 / x * p.I₀ x * p.I₁ x := by
  apply lommel₁ (x := x) (hx := hx)

theorem paper_phi_of_kinematics {ka x β γ : ℝ} (hx : 0 < x)
    (hγ : γ ^ 2 - β ^ 2 * γ ^ 2 = 1) (hk : β ^ 2 * γ ^ 2 = (ka / x) ^ 2) :
    p.phiE ka x = p.A x + γ ^ 2 * p.B x ∧
    p.phiH ka x = β ^ 2 * γ ^ 2 * p.B x := by
  apply phi_of_kinematics (ka := ka) (x := x) (β := β) (γ := γ) (hx := hx) (hγ := hγ) (hk := hk)

theorem paper_phi_sub_of_pos (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    p.phiE ka x - p.phiH ka x = 2 / x * p.I₀ x * p.I₁ x := by
  apply phi_sub_of_pos (ka := ka) (x := x) (hx := hx)

theorem paper_phi_sub_zero (ka : ℝ) : p.phiE ka 0 - p.phiH ka 0 = 1 := by
  apply phi_sub_zero (ka := ka)

theorem paper_phi_sub_pos (ka : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.phiE ka x - p.phiH ka x := by
  apply phi_sub_pos (ka := ka) (x := x) (hx := hx)

theorem paper_phi_pos {ka x : ℝ} (hk : 0 < ka) (hx : 0 ≤ x) :
    0 < p.phiE ka x ∧ 0 < p.phiH ka x := by
  apply phi_pos (ka := ka) (x := x) (hk := hk) (hx := hx)

end Pair
end Cavity.Bessel
end

/-! ## Acceleration -/

section

namespace Cavity

theorem paper_exterior_balance (m : Cell) :
    m.magnetic.exterior - m.electric.exterior = m.electric.bore - m.magnetic.bore := by
  apply exterior_balance (m := m)

theorem paper_dual_difference (area eps mu ampE ampH phiE phiH : ℝ) :
    area / 4 * (eps * ampE * phiE + mu * ampH * phiH) -
    area / 4 * (eps * ampE * phiH + mu * ampH * phiE) =
    area / 4 * (eps * ampE - mu * ampH) * (phiE - phiH) := by
  apply dual_difference (area := area) (eps := eps) (mu := mu) (ampE := ampE) (ampH := ampH)
    (phiE := phiE) (phiH := phiH)

theorem paper_capacitive (area eps : ℝ) (amp : ℂ) (phiE phiH : ℝ)
    (ha : 0 < area) (he : 0 < eps) (hv : amp ≠ 0) (hd : phiH < phiE) :
    0 < area / 4 * eps * ‖amp‖ ^ 2 * phiE - area / 4 * eps * ‖amp‖ ^ 2 * phiH := by
  apply capacitive (area := area) (eps := eps) (amp := amp) (phiE := phiE) (phiH := phiH) (ha := ha)
    (he := he) (hv := hv) (hd := hd)

namespace Acceleration
variable {m : Cell} (a : Acceleration m)

theorem paper_ratio : a.ceiling false = 2 * a.ceiling true := by
  apply ratio

theorem paper_bound : a.impedance ≤ a.ceiling a.standing := by
  apply bound

theorem paper_length_bound : a.impedance / a.length ≤
    wave a.standing * (a.eta * a.k) / (Real.pi * (a.k * a.radius) ^ 2 * a.phiE) := by
  apply length_bound

theorem paper_strict (hv : a.voltage ≠ 0)
    (continuation : m.electric.exterior = 0 → a.voltage = 0) :
    a.impedance < a.ceiling a.standing := by
  apply strict (hv := hv) (continuation := continuation)

end Acceleration
end Cavity
end

/-! ## Kinematics -/

section

open Filter Real
open scoped Topology
namespace Cavity
noncomputable section

theorem paper_physical_light_line (p : Bessel.Pair) (s : p.Taylor) (ka : ℝ) :
    Tendsto (fun β => p.phiE ka (argument ka β)) (𝓝[<] 1) (𝓝 (1 + ka ^ 2 / 8)) ∧
    Tendsto (fun β => p.phiH ka (argument ka β)) (𝓝[<] 1) (𝓝 (ka ^ 2 / 8)) ∧
    Tendsto (fun β => p.phiE ka (argument ka β) - p.phiH ka (argument ka β))
      (𝓝[<] 1) (𝓝 1) := by
  apply physical_light_line (p := p) (s := s) (ka := ka)

theorem paper_physical_arguments {ka β : ℝ} (hk : 0 < ka) (hb : 0 < β) (hl : β < 1) :
    0 < argument ka β ∧
    (1 / √(1 - β^2))^2 - β^2 * (1 / √(1 - β^2))^2 = 1 ∧
    β^2 * (1 / √(1 - β^2))^2 = (ka / argument ka β)^2 := by
  apply physical_arguments (ka := ka) (β := β) (hk := hk) (hb := hb) (hl := hl)

theorem paper_accelerated {m : Cell} (a : Acceleration m) (p : Bessel.Pair)
    (β : ℝ) (hphi : a.phiE = p.phiE (a.k * a.radius) (argument (a.k * a.radius) β))
    (_speed : 0 < β ∧ β ≤ 1) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) ∧
    a.impedance / a.length ≤ wave a.standing * (a.eta * a.k) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) := by
  apply accelerated (m := m) (a := a) (p := p) (β := β) (hphi := hphi)

theorem paper_light_speed {m : Cell} (a : Acceleration m)
    (hphi : a.phiE = 1 + (a.k * a.radius)^2 / 8) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius)^2 * (1 + (a.k * a.radius)^2 / 8)) := by
  apply light_speed (m := m) (a := a) (hphi := hphi)

theorem paper_equal_split (u v : ℂ) :
    u + v = 0 ↔ u = (u-v) / 2 ∧ -v = (u-v) / 2 := by
  apply equal_split (u := u) (v := v)

theorem paper_pure_penalty (x : ℝ) : 0 < Dipole.poly x 12 / Dipole.poly x 48 ∧
    Dipole.poly x 12 / Dipole.poly x 48 < 1 := by
  apply pure_penalty (x := x)

theorem paper_subwavelength :
    Tendsto (fun x => Dipole.poly x 48 / Dipole.poly x 12) (𝓝[>] 0) (𝓝 4) := by
  apply subwavelength

theorem paper_penalty_at_example :
    3.665 < Dipole.poly 0.352 48 / Dipole.poly 0.352 12 ∧
    Dipole.poly 0.352 48 / Dipole.poly 0.352 12 < 3.675 := by
  apply penalty_at_example

end
end Cavity
end

/-! ## Jacket -/

section

namespace Cavity.Jacket
open Filter Set MeasureTheory Asymptotics
open scoped Topology

theorem paper_exists_tuning {F : ℝ → ℝ → ℝ} {f k h C l u : ℝ}
    (hf : 0 < f) (hk : 0 < k) (hh : 0 < h)
    (hl : l < lambda0 f k h) (hu : lambda0 f k h < u)
    (hzero : ∀ x ∈ Icc l u, F x 0 = f - k * x * h)
    (hF : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ContinuousOn (fun x => F x δ) (Icc l u) ∧
      ∀ x ∈ Icc l u, |F x δ - (f - k * x * h)| ≤ C * δ) :
    ∃ lam : ℝ → ℝ, Tuning F l u (lambda0 f k h) (C / (k * h)) lam := by
  apply exists_tuning (F := F) (f := f) (k := k) (h := h) (C := C) (l := l) (u := u) (hf := hf)
    (hk := hk) (hh := hh) (hl := hl) (hu := hu) (hzero := hzero) (hF := hF)

variable {V : Type*} [NormedAddCommGroup V]

theorem paper_saturation {E : ℝ → ℝ → V} {w M σ ε η c k L a A Φ B : ℝ}
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hL : 0 < L) (hA : 0 < A)
    (hΦ : 0 < Φ) (hB : 0 < B) (hw : 0 ≤ w) (hE : BoundedJacket w a M E)
    (hη : ε * c * η = 1)
    (hbore : σ * (2 * B) = ε * Real.pi * a ^ 2 * L * A ^ 2 * Φ) :
    Tendsto (fun δ => 2 * (B + exteriorEnergy w a E δ)) (𝓝[>] 0) (𝓝 (2 * B)) ∧
    Tendsto (fun δ => rq (L * A) (c * k) B (exteriorEnergy w a E δ))
      (𝓝[>] 0) (𝓝 (rqCeiling σ η k L a Φ)) ∧
    Tendsto (fun δ => rq (L * A) (c * k) B (exteriorEnergy w a E δ) /
      rqCeiling σ η k L a Φ) (𝓝[>] 0) (𝓝 1) := by
  apply saturation (E := E) (w := w) (M := M) (σ := σ) (ε := ε) (η := η) (c := c) (k := k) (L := L)
    (a := a) (A := A) (Φ := Φ) (B := B) (hc := hc) (hk := hk) (ha := ha) (hL := hL) (hA := hA)
    (hΦ := hΦ) (hB := hB) (hw := hw) (hE := hE) (hη := hη) (hbore := hbore)

end Cavity.Jacket
end

/-! ## Terminal -/

section

namespace Cavity.Jacket
open Filter Set
open scoped Topology

theorem paper_variation {f h : ℝ → ℝ} {k a M δ : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hc : ContinuousOn h (Icc 0 1))
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (δ * (k*f t - h t / (a+δ*t))) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ |h t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |h x - h 0| ≤ δ * (k*M + M/a) := by
  apply variation (f := f) (h := h) (k := k) (a := a) (M := M) (δ := δ) (hk := hk) (ha := ha)
    (hm := hm) (hd := hd) (hc := hc) (hh := hh) (b := b) (x := x) (hx := hx)

theorem paper_terminal_bound {f h : ℝ → ℝ} {k a M δ β lam B : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hβ : 0 < β) (hl : |lam| ≤ B)
    (fc : ContinuousOn f (Icc 0 1)) (hc : ContinuousOn h (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (-k * (lam - δ/β^2) * h t) t)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (δ * (k*f t - h t / (a+δ*t))) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ |h t| ≤ M) :
    |f 1 - (f 0 - k*lam*h 0)| ≤ (k*B*(k*M+M/a) + k*M/β^2) * δ := by
  apply terminal_bound (f := f) (h := h) (k := k) (a := a) (M := M) (δ := δ) (β := β) (lam := lam)
    (B := B) (hk := hk) (ha := ha) (hm := hm) (hd := hd) (hβ := hβ) (hl := hl) (fc := fc) (hc := hc)
    (hf := hf) (hh := hh) (b := b)

theorem paper_tuned_ode {f h : ℝ → ℝ → ℝ → ℝ} {k a M β l u f₀ h₀ : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hβ : 0 < β)
    (hf₀ : 0 < f₀) (hh₀ : 0 < h₀)
    (hl : l < lambda0 f₀ k h₀) (hu : lambda0 f₀ k h₀ < u)
    (continuous : ∀ δ ∈ Icc (0:ℝ) 1, ContinuousOn (fun x => f x δ 1) (Icc l u))
    (data : ∀ x ∈ Icc l u, ∀ δ ∈ Icc (0:ℝ) 1,
        f x δ 0 = f₀ ∧ h x δ 0 = h₀ ∧
        ContinuousOn (f x δ) (Icc 0 1) ∧ ContinuousOn (h x δ) (Icc 0 1) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f x δ) (-k*(x-δ/β^2)*h x δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h x δ) (δ*(k*f x δ t-h x δ t/(a+δ*t))) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |f x δ t| ≤ M ∧ |h x δ t| ≤ M) :
    ∃ D lam, Tuning (fun x δ => f x δ 1) l u (lambda0 f₀ k h₀) D lam := by
  apply tuned_ode (f := f) (h := h) (k := k) (a := a) (M := M) (β := β) (l := l) (u := u) (f₀ := f₀)
    (h₀ := h₀) (hk := hk) (ha := ha) (hm := hm) (hβ := hβ) (hf₀ := hf₀) (hh₀ := hh₀) (hl := hl)
    (hu := hu) (continuous := continuous) (data := data)

end Cavity.Jacket
end

/-! ## JacketSolve -/

section

namespace Cavity.Jacket
open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
section Volterra
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X]
end Volterra
section Parameters
variable {l u d : ℝ}

theorem paper_field_family {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (f₀ h₀ : ℝ) (hlu : l ≤ u) :
    ∃ d : ℝ, 0 < d ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ f h : ℝ → ℝ → ℝ → ℝ,
      (∀ δ, Continuous (fun x => f x δ 1)) ∧
      ∀ x ∈ Icc l u, ∀ δ ∈ Icc (0:ℝ) d,
        f x δ 0 = f₀ ∧ h x δ 0 = h₀ ∧
        Continuous (f x δ) ∧ Continuous (h x δ) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f x δ) (-k*(x-δ/β^2)*h x δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h x δ) (δ*(k*f x δ t-h x δ t/(a+δ*t))) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |f x δ t| ≤ M ∧ |h x δ t| ≤ M := by
  apply field_family (a := a) (k := k) (β := β) (ha := ha) (hk := hk) (hb := hb) (f₀ := f₀)
    (h₀ := h₀) (hlu := hlu)

end Parameters

theorem paper_exact_family {a k β f₀ h₀ l u : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hf₀ : 0 < f₀) (hh₀ : 0 < h₀)
    (hl : l < lambda0 f₀ k h₀) (hu : lambda0 f₀ k h₀ < u) :
    ∃ (f h : ℝ → ℝ → ℝ → ℝ) (M D : ℝ) (lam : ℝ → ℝ),
      Tuning (fun x δ => f x δ 1) l u (lambda0 f₀ k h₀) D lam ∧ 0 ≤ M ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        f (lam δ) δ 0 = f₀ ∧ h (lam δ) δ 0 = h₀ ∧ f (lam δ) δ 1 = 0 ∧
        Continuous (f (lam δ) δ) ∧ Continuous (h (lam δ) δ) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f (lam δ) δ)
          (-k*(lam δ-δ/β^2)*h (lam δ) δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h (lam δ) δ)
          (δ*(k*f (lam δ) δ t-h (lam δ) δ t/(a+δ*t))) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |f (lam δ) δ t| ≤ M ∧ |h (lam δ) δ t| ≤ M := by
  apply exact_family (a := a) (k := k) (β := β) (f₀ := f₀) (h₀ := h₀) (l := l) (u := u) (ha := ha)
    (hk := hk) (hb := hb) (hf₀ := hf₀) (hh₀ := hh₀) (hl := hl) (hu := hu)

end
end Cavity.Jacket
end

/-! ## JacketLimit -/

section

namespace Cavity.Jacket
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

theorem paper_bound_magnitude {a β M w : ℝ} (hb : 0 < β) (hm : 0 ≤ M)
    {f h : ℝ → ℝ → ℝ}
    (control : ∀ᶠ δ : ℝ in 𝓝[>] 0, Continuous (f δ) ∧ Continuous (h δ) ∧
      ∀ t ∈ Icc (0:ℝ) 1, |f δ t| ≤ M ∧ |h δ t| ≤ M) :
    BoundedJacket w a (M+M/β) (magnitude a β f h) := by
  apply bound_magnitude (a := a) (β := β) (M := M) (w := w) (hb := hb) (hm := hm) (f := f) (h := h)
    (control := control)

theorem paper_matching {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) :
    0 < Radial.u ((k/β)^2-k^2) a ∧ 0 < k * Radial.v ((k/β)^2-k^2) a := by
  apply matching (a := a) (k := k) (β := β) (ha := ha) (hk := hk) (hb := hb) (hle := hle)

theorem paper_synchronous_root {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    lambda0 (Radial.u 0 a) k (k * Radial.v 0 a) = 2/(k^2*a) := by
  apply synchronous_root (k := k) (a := a) (hk := hk) (ha := ha)

theorem paper_jacket_root {k a κ : ℝ} (hκ : 0 < κ)
    (_positive : 0 < k ∧ 0 < a) :
    lambda0 (Radial.u (κ^2) a) k (k * Radial.v (κ^2) a) =
      κ * Series.first 1 (κ*a) / (k^2 * Series.second 1 (κ*a)) := by
  apply jacket_root (k := k) (a := a) (κ := κ) (hκ := hκ)

theorem paper_sharp {a k β ε η c L : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (hle : β ≤ 1) (he : 0 < ε) (hc : 0 < c) (hl : 0 < L)
    (vac : ε*c*η = 1) (standing : Bool) :
    let d := (k/β)^2-k^2
    let A := Radial.u d a
    let H := k * Radial.v d a
    let x := lambda0 A k H
    let Φ := Series.eFactor (k*a) (argument (k*a) β)
    let σ := wave standing
    ∃ (F G : ℝ → ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (D : ℝ),
      let f := fun δ => F (lam δ) δ
      let h := fun δ => G (lam δ) δ
      Tuning (fun y δ => F y δ 1) (x/2) (2*x) x D lam ∧
      (∀ᶠ δ : ℝ in 𝓝[>] 0,
        f δ 0 = A ∧ h δ 0 = H ∧ f δ 1 = 0 ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (f δ) (-k*(lam δ-δ/β^2)*h δ t) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (h δ) (δ*(k*f δ t-h δ t/(a+δ*t))) t)) ∧
      Tendsto (shellEnergy ε L a β σ f h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ => rq L (c*k) (boreEnergy ε L a Φ σ) (shellEnergy ε L a β σ f h δ))
        (𝓝[>] 0) (𝓝 (rqCeiling σ η k L a Φ)) := by
  apply sharp (a := a) (k := k) (β := β) (ε := ε) (η := η) (c := c) (L := L) (ha := ha) (hk := hk)
    (hb := hb) (hle := hle) (he := he) (hc := hc) (hl := hl) (vac := vac) (standing := standing)

end
end Cavity.Jacket
end

/-! ## FinitePipe -/

section

open Real Set MeasureTheory
namespace Cavity.FinitePipe
noncomputable section
variable {W : ℝ → ℝ} (w : Weight W)

theorem paper_cubic {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (y : ℝ) (hy : 1 ≤ |y|) :
    |y| ^ 3 * (window L δ y ^ 2 / W y) ≤ 2 * w.C * (4 / δ) ^ 2 := by
  apply cubic (L := L) (δ := δ) (hL := hL) (hd := hd) (y := y) (hy := hy)

include w in
theorem paper_cost_integrable {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) :
    Integrable (fun y => window L δ y ^ 2 / W y) := by
  apply cost_integrable (w := w) (L := L) (δ := δ) (hL := hL) (hd := hd)

include w in
theorem paper_ceiling {L ω ε I₀ U : ℝ} {V : ℂ} (F : ℝ → ℂ)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hi : 0 < I₀) (hu : 0 < U)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (energy : ε / 2 * ((∫ y, W y * ‖F y‖ ^ 2) / (2 * π)) ≤ U)
    (trace : ∀ δ, 0 < δ → (∫ y, F y * (window L δ y : ℂ)) =
      ((2 * π * I₀ : ℝ) : ℂ) * V)
    (_pairings : ∀ δ : ℝ, 0 < δ →
      Integrable (fun y => F y * (FinitePipe.window L δ y : ℂ))) :
    ‖V‖ ^ 2 / (ω * U) ≤ sInf (cost L ω ε I₀ W '' Ioi 0) ∧
    sInf (cost L ω ε I₀ W '' Ioi 0) ≤ cost L ω ε I₀ W 1 := by
  apply ceiling (w := w) (L := L) (ω := ω) (ε := ε) (I₀ := I₀) (U := U) (V := V) (F := F) (hl := hl)
    (ho := ho) (he := he) (hi := hi) (hu := hu) (hf := hf) (energy := energy) (trace := trace)

end
end Cavity.FinitePipe
end

/-! ## PipeWeight -/

section

namespace Cavity.PipeWeight
open Series Set Real MeasureTheory
noncomputable section

theorem paper_trans_nonneg (t : ℝ) : 0 ≤ trans t := by
  apply trans_nonneg (t := t)

theorem paper_long_lower {t : ℝ} (ht : 0 ≤ t) : 1 ≤ long t := by
  apply long_lower (t := t) (ht := ht)

theorem paper_cross_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t * family 1 t ≤ 2 * long t := by
  apply cross_bound (t := t) (ht := ht)

theorem paper_ratio_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t ^ 2 ≤ (1 + 2 * √t) * long t := by
  apply ratio_bound (t := t) (ht := ht)

theorem paper_regular_denominator {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    family 0 (arg a k z) ≠ 0 := by
  apply regular_denominator (a := a) (k := k) (j := j) (ha := ha) (hk := hk) (hj := hj) (cut := cut)
    (z := z)

theorem paper_comparison {a k z : ℝ} (ha : 0 < a) :
    family 0 (arg a k z) ^ 2 ≤ (1 + a*|z|) * energy a k z := by
  apply comparison (a := a) (k := k) (z := z) (ha := ha)

theorem paper_positive {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    0 < weight a k z := by
  apply positive (a := a) (k := k) (z := z) (ha := ha) (hn := hn)

theorem paper_reciprocal {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    1 / weight a k z ≤ (1 + a * |z|) / (π * a^2) := by
  apply reciprocal (a := a) (k := k) (z := z) (ha := ha) (hn := hn)

theorem paper_continuous_weight {a k : ℝ}
    (hn : ∀ z, family 0 (arg a k z) ≠ 0) : Continuous (weight a k) := by
  apply continuous_weight (a := a) (k := k) (hn := hn)

theorem paper_translated {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (k₀ : ℝ) :
    Nonempty (FinitePipe.Weight (fun y => weight a k (y+k₀))) := by
  apply translated (a := a) (k := k) (j := j) (ha := ha) (hk := hk) (hj := hj) (cut := cut)
    (k₀ := k₀)

theorem paper_light_line {a k z : ℝ} (he : z^2 = k^2) :
    weight a k z = π*a^2*(1 + (k*a)^2/8) := by
  apply light_line (a := a) (k := k) (z := z) (he := he)

theorem paper_center (a k : ℝ)
    (_regular : first (-1) (k*a) ≠ 0) :
    weight a k 0 = π*a^2 * (first (-1) (k*a)^2 + second (-1) (k*a)^2) /
      first (-1) (k*a)^2 := by
  apply center (a := a) (k := k)

theorem paper_exterior {a k z x : ℝ} (hx : 0 < x) (h : arg a k z = x^2/4) :
    weight a k z = π*a^2 * eFactor (k*a) x / first 1 x ^ 2 := by
  apply exterior (a := a) (k := k) (z := z) (x := x) (hx := hx) (h := h)

theorem paper_denominator_pos {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    0 < family 0 (arg a k z) := by
  apply denominator_pos (a := a) (k := k) (j := j) (ha := ha) (hk := hk) (hj := hj) (cut := cut)
    (z := z)

theorem paper_finite_ceiling {a k j k₀ L ω ε U : ℝ} {V : ℂ} (F : ℝ → ℂ)
    (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hu : 0 < U)
    (hf : Integrable (fun y => weight a k (y+k₀) * ‖F y‖ ^ 2))
    (plancherel : ε / 2 * ((∫ y, weight a k (y+k₀) * ‖F y‖ ^ 2) / (2 * π)) ≤ U)
    (trace : ∀ δ, 0 < δ → (∫ y, F y * (FinitePipe.window L δ y : ℂ)) =
      ((2 * π * family 0 (arg a k k₀) : ℝ) : ℂ) * V)
    (_pairings : ∀ δ : ℝ, 0 < δ →
      Integrable (fun y => F y * (FinitePipe.window L δ y : ℂ))) :
    let price := FinitePipe.cost L ω ε (family 0 (arg a k k₀)) (fun y => weight a k (y+k₀))
    (∀ δ, 0 < δ → Integrable (fun y => FinitePipe.window L δ y ^ 2 / weight a k (y+k₀))) ∧
    ‖V‖ ^ 2 / (ω * U) ≤ sInf (price '' Ioi 0) ∧ sInf (price '' Ioi 0) ≤ price 1 := by
  apply finite_ceiling (a := a) (k := k) (j := j) (k₀ := k₀) (L := L) (ω := ω) (ε := ε) (U := U)
    (V := V) (F := F) (ha := ha) (hk := hk) (hj := hj) (cut := cut) (hl := hl) (ho := ho) (he := he)
    (hu := hu) (hf := hf) (plancherel := plancherel) (trace := trace)

end
end Cavity.PipeWeight
end

/-! ## Window -/

section

namespace Cavity.Window
open MeasureTheory Set Real
open scoped Convolution FourierTransform
noncomputable section

theorem paper_integrable_box (d : ℝ) : Integrable (box d) := by
  apply integrable_box (d := d)

theorem paper_flat {L δ x : ℝ} (hd : 0 < δ) (hx : |x| ≤ L/2) : ramp L δ x = 1 := by
  apply flat (L := L) (δ := δ) (x := x) (hd := hd) (hx := hx)

theorem paper_support {L δ x : ℝ} (hx : L/2 + δ < |x|)
    (_width : 0 < δ) (_length : 0 < L) : ramp L δ x = 0 := by
  apply support (L := L) (δ := δ) (x := x) (hx := hx)

theorem paper_transform_box {d : ℝ} (hd : 0 < d) (y : ℝ) :
    𝓕 (box d) (-y/(2*π)) = ((d * sinc (d*y/2) : ℝ) : ℂ) := by
  apply transform_box (d := d) (hd := hd) (y := y)

theorem paper_transform {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    𝓕 (ramp L δ) (-y/(2*π)) = (FinitePipe.window L δ y : ℂ) := by
  apply transform (L := L) (δ := δ) (hl := hl) (hd := hd) (y := y)

theorem paper_formula (L δ x : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : ramp L δ x = ↑(overlap L δ x) / (δ:ℂ) := by
  apply formula (L := L) (δ := δ) (x := x)

theorem paper_lipschitz (L δ : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : ∃ K, LipschitzWith K (ramp L δ) := by
  apply lipschitz (L := L) (δ := δ)

theorem paper_compact (L δ : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : HasCompactSupport (ramp L δ) := by
  apply compact (L := L) (δ := δ)

theorem paper_pairing {L : ℝ} (hl : 0 < L) (F : ℝ → ℂ) (T : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    (total : T 1 = F 0)
    (vanish : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → (∀ x, |x| ≤ L/2 → g x = 0) → T g = 0)
    (duality : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → HasCompactSupport g →
      (∫ y, F y * 𝓕 g (-y/(2*π))) = ((2 * π : ℝ) : ℂ) * T g) (δ : ℝ) (hd : 0 < δ)
    (_product : Integrable (fun y => F y * (FinitePipe.window L δ y : ℂ))) :
    (∫ y, F y * (FinitePipe.window L δ y : ℂ)) = ((2 * π : ℝ) : ℂ) * F 0 := by
  apply pairing (L := L) (hl := hl) (F := F) (T := T) (total := total) (vanish := vanish)
    (duality := duality) (δ := δ) (hd := hd)

end
end Cavity.Window
end

/-! ## Infinite -/

section

namespace Cavity.Infinite
open Monopole Radial Filter MeasureTheory Set Real
open scoped Topology
noncomputable section
variable {a k z j : ℝ}

theorem paper_no_zero (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (x : ℝ) (hx : x ∈ Icc 0 a) (z : ℝ) : u (z^2-k^2) x ≠ 0 := by
  apply no_zero (hk := hk) (hj := hj) (cut := cut) (x := x) (hx := hx) (z := z)

theorem paper_radial_limit (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j) :
    Tendsto s.ez (𝓝[<] a) (𝓝 (s.ez 0 * u (z^2-k^2) a)) := by
  apply radial_limit (s := s) (ha := ha) (hk := hk) (hj := hj) (cut := cut)

theorem paper_slice (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    {F : ℂ} (trace : Tendsto s.ez (𝓝[<] a) (𝓝 F)) :
    sectionEnergy s = PipeWeight.weight a k z * ‖F‖^2 := by
  apply slice (s := s) (ha := ha) (hk := hk) (hj := hj) (cut := cut) (F := F) (trace := trace)

theorem paper_finite_pipe {k₀ L ω ε U : ℝ} (F : ℝ → ℂ) (s : ∀ y : ℝ, Sector a k (y+k₀))
    (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (hl : 0 < L) (ho : 0 < ω) (he : 0 < ε) (hu : 0 < U)
    (boundary : ∀ᵐ y, Tendsto (s y).ez (𝓝[<] a) (𝓝 (F y)))
    (at_target : Tendsto (s 0).ez (𝓝[<] a) (𝓝 (F 0)))
    (hf : Integrable (fun y => sectionEnergy (s y)))
    (plancherel : ε / 2 * ((∫ y, sectionEnergy (s y)) / (2 * π)) ≤ U)
    (pairing : ∀ δ, 0 < δ → (∫ y, F y * (FinitePipe.window L δ y : ℂ)) =
      ((2 * π : ℝ) : ℂ) * F 0)
    (_pairings : ∀ δ : ℝ, 0 < δ →
      Integrable (fun y => F y * (FinitePipe.window L δ y : ℂ))) :
    let price := FinitePipe.cost L ω ε (u (k₀^2-k^2) a) (fun y => PipeWeight.weight a k (y+k₀))
    ‖(s 0).ez 0‖ ^ 2 / (ω * U) ≤ sInf (price '' Ioi 0) ∧ sInf (price '' Ioi 0) ≤ price 1 := by
  apply finite_pipe (k₀ := k₀) (L := L) (ω := ω) (ε := ε) (U := U) (F := F) (s := s) (ha := ha)
    (hk := hk) (hj := hj) (cut := cut) (hl := hl) (ho := ho) (he := he) (hu := hu)
    (boundary := boundary) (at_target := at_target) (hf := hf) (plancherel := plancherel)
    (pairing := pairing)

end
end Cavity.Infinite
end

/-! ## Symmetry -/

section

open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.FinitePipe
noncomputable section

theorem paper_pointwise (p : ℂ) (hp : ‖p‖ = 1) (g : ℝ → ℝ) (x : ℝ) :
    ‖symmetricWindow p g x‖^2 =
    (g x^2 + g (-x)^2 + 2*(p^2).re*g x*g (-x))/4 := by
  apply pointwise (p := p) (hp := hp) (g := g) (x := x)

theorem paper_real_pairing {F : ℝ → ℂ} {p : ℂ} {g : ℝ → ℝ} {z : ℝ}
    (symm : ∀ x, F (-x) = conj (F x))
    (hi : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    (∫ x, F x * symmetricWindow p g x) = (z : ℂ) := by
  apply real_pairing (F := F) (p := p) (g := g) (z := z) (symm := symm) (hi := hi) (phase := phase)

theorem paper_cross_integrable {W g : ℝ → ℝ} (hw : ∀ x, 0 < W x)
    (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => g x * g (-x) / W x) := by
  apply cross_integrable (W := W) (g := g) (hw := hw) (hc := hc) (hg := hg) (he := he) (hi := hi)

theorem paper_symmetric_cost {W g : ℝ → ℝ} {p : ℂ} (hp : ‖p‖ = 1)
    (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => ‖symmetricWindow p g x‖ ^ 2 / W x) ∧
    (∫ x, ‖symmetricWindow p g x‖ ^ 2 / W x) ≤
      ((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2 := by
  apply symmetric_cost (W := W) (g := g) (p := p) (hp := hp) (hw := hw) (hc := hc) (hg := hg)
    (he := he) (hi := hi)

theorem paper_weighted_complex {W : ℝ → ℝ} (F g : ℝ → ℂ)
    (hp : ∀ y, 0 < W y)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (hg : Integrable (fun y => ‖g y‖ ^ 2 / W y))
    {A : ℝ} (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A)
    (_product : Integrable (fun y => F y * g y)) :
    ‖∫ y, F y * g y‖ ^ 2 ≤ A * (∫ y, ‖g y‖ ^ 2 / W y) := by
  apply weighted_complex (W := W) (F := F) (g := g) (hp := hp) (hf := hf) (hg := hg) (A := A)
    (ha := ha) (hb := hb)

theorem paper_standing_tightening {F : ℝ → ℂ} {p : ℂ} {g W : ℝ → ℝ} {z A : ℝ}
    (hp : ‖p‖ = 1) (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g)
    (he : ∀ x, W (-x) = W x) (hi : Integrable (fun x => g x ^ 2 / W x))
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A)
    (symm : ∀ x, F (-x) = conj (F x))
    (hfg : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    z ^ 2 ≤ A * (((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2) := by
  apply standing_tightening (F := F) (p := p) (g := g) (W := W) (z := z) (A := A) (hp := hp)
    (hw := hw) (hc := hc) (hg := hg) (he := he) (hi := hi) (hf := hf) (ha := ha) (hb := hb)
    (symm := symm) (hfg := hfg) (phase := phase)

end
end Cavity.FinitePipe
end

/-! ## Mode -/

section

namespace Cavity.Mode
open Stress Real
noncomputable section

theorem paper_maxwell (k : ℝ) (u v x y : ℂ) :
    MaxwellAt 1 1 k 0 (electric k u v x y) (magnetic k u v x y)
      (electricJet k u v x y) (magneticJet k u v x y) := by
  apply maxwell (k := k) (u := u) (v := v) (x := x) (y := y)

theorem paper_field_derivatives (k : ℝ) (u v x y : ℂ) (i : Fin 3) :
    HasDerivAt (fun t => electric k u v t y i) (electricJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => electric k u v x t i) (electricJet k u v x y 1 i) y ∧
    HasDerivAt (fun t => magnetic k u v t y i) (magneticJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => magnetic k u v x t i) (magneticJet k u v x y 1 i) y := by
  apply field_derivatives (k := k) (u := u) (v := v) (x := x) (y := y) (i := i)

theorem paper_kick (k : ℝ) (u v : ℂ) :
    electric k u v 0 0 0 - magnetic k u v 0 0 1 = u-v ∧
    HasDerivAt (fun x => electric k u v x 0 2) (Complex.I * k * (u-v)) 0 := by
  apply kick (k := k) (u := u) (v := v)

theorem paper_angular_integral (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      (‖w + d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * cos θ ^ 2 +
        ‖w - d‖ ^ 2 * sin θ ^ 2) = Dipole.angular k r w p := by
  apply angular_integral (k := k) (r := r) (w := w) (p := p)

theorem paper_angular_magnetic (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      ‖w + d‖ ^ 2 * cos θ ^ 2 +
      (‖w - d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * sin θ ^ 2) =
      Dipole.angular k r w p := by
  apply angular_magnetic (k := k) (r := r) (w := w) (p := p)

end
end Cavity.Mode
end

/-! ## Classification -/

section

namespace Cavity.Classification
open Set
namespace System
variable {a : ℝ} {K : ℂ} (s : System a K)

theorem paper_longitudinal_sum {r : ℝ} (hr : r ∈ Ioo 0 a) : s.ez r + s.hz r = 0 := by
  apply longitudinal_sum (r := r) (hr := hr)

theorem paper_transverse_balance (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r + s.ep r = s.hp r - s.hr r := by
  apply transverse_balance (hk := hk) (r := r) (hr := hr)

theorem paper_differences (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    s.er r - s.hp r = s.er 0 - s.hp 0 ∧ s.er r - s.ep r = 2 * s.er 0 := by
  apply differences (hk := hk) (r := r) (hr := hr)

theorem paper_longitudinal (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.ez r = K * (s.er 0 - s.hp 0) * r ∧ s.hz r = -K * (s.er 0 - s.hp 0) * r := by
  apply longitudinal (hk := hk) (r := r) (hr := hr)

theorem paper_radial (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = s.er 0 - K^2 * (s.er 0 - s.hp 0) * (r:ℂ)^2 / 4 := by
  apply radial (hk := hk) (r := r) (hr := hr)

theorem paper_complete {k : ℝ} (hk : k ≠ 0) (p : System a (Complex.I * k))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    let u := p.er 0
    let v := p.hp 0
    let d := Mode.quad k u v * (r:ℂ)^2
    p.ez r = Complex.I * k * (u-v) * r ∧ p.hz r = -Complex.I * k * (u-v) * r ∧
    p.er r = u + d ∧ p.ep r = -u + d ∧ p.hr r = v - d ∧ p.hp r = v + d := by
  apply complete (k := k) (hk := hk) (p := p) (r := r) (hr := hr)

end System
end Cavity.Classification
end

/-! ## Polar -/

section

open Real
namespace Cavity.Mode
open Stress

theorem paper_electric_energy (k r θ : ℝ) (u v : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (u-v)
    absSq (electric k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ))) =
      (‖u + d‖ ^ 2 + k^2 * r^2 * ‖u-v‖^2) * cos θ ^ 2 + ‖u-d‖^2 * sin θ ^ 2 := by
  apply electric_energy (k := k) (r := r) (θ := θ) (u := u) (v := v)

theorem paper_magnetic_energy (k r θ : ℝ) (u v : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (u-v)
    absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ))) =
      ‖v+d‖ ^ 2 * cos θ ^ 2 + (‖v-d‖ ^ 2 + k^2 * r^2 * ‖u-v‖^2) * sin θ ^ 2 := by
  apply magnetic_energy (k := k) (r := r) (θ := θ) (u := u) (v := v)

theorem paper_angular_from_fields (k r : ℝ) (u v : ℂ) :
    (∫ θ in (0:ℝ)..2*π, absSq (electric k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r u (u-v) ∧
    (∫ θ in (0:ℝ)..2*π, absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r v (u-v) := by
  apply angular_from_fields (k := k) (r := r) (u := u) (v := v)

end Cavity.Mode
end

/-! ## Budget -/

section

namespace Cavity.Dipole

theorem paper_projection_budget (p : Spectrum) (n : ℤ) (standing : Bool) (power : ℝ)
    (part : power ≤ p.mode (1,n) + p.mode (-1,n))
    (pairing : standing = true → ∃ r : ℤ, n ≠ r ∧
      p.mode (1,r) = p.mode (-1,n) ∧ p.mode (-1,r) = p.mode (1,n)) :
    4 / wave standing * power ≤ 2 * p.total := by
  apply projection_budget (p := p) (n := n) (standing := standing) (power := power) (part := part)
    (pairing := pairing)

theorem paper_partner_budget (p : Spectrum) (n : ℤ) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period (0,n) ≠ 0)
    (h : ∀ i, p.mode (partner anti i) = p.mode i) :
    ∃ r : ℤ, n ≠ r ∧ p.mode (1,r) = p.mode (-1,n) ∧ p.mode (-1,r) = p.mode (1,n) := by
  apply partner_budget (p := p) (n := n) (anti := anti) (period := period) (hk := hk) (h := h)

theorem paper_from_projection (m : Cell) (n : ℤ) (standing : Bool)
    {ε L k a η : ℝ} (u v : ℂ)
    (hε : 0 < ε) (hL : 0 < L) (hk : 0 < k) (ha : 0 < a) (hη : 0 < η)
    (hU : 0 < m.energy) (vac : m.omega * ε = k / η)
    (electric : bore ε L k a u (u-v) ≤ m.electric.mode (1,n) + m.electric.mode (-1,n))
    (magnetic : bore ε L k a v (u-v) ≤ m.magnetic.mode (1,n) + m.magnetic.mode (-1,n))
    (backward : standing = true → ∃ anti : Bool,
      axial (if anti then Real.pi else 0) L (0,n) ≠ 0 ∧
      (∀ i, m.electric.mode (partner anti i) = m.electric.mode i) ∧
      (∀ i, m.magnetic.mode (partner anti i) = m.magnetic.mode i)) :
    Inputs ε L k a η m.omega (wave standing) m.energy u v (u-v) (u+v) ((L:ℂ)*(u-v)) := by
  apply from_projection (m := m) (n := n) (standing := standing) (ε := ε) (L := L) (k := k) (a := a)
    (η := η) (u := u) (v := v) (hε := hε) (hL := hL) (hk := hk) (ha := ha) (hη := hη) (hU := hU)
    (vac := vac) (electric := electric) (magnetic := magnetic) (backward := backward)

end Cavity.Dipole
end

/-! ## Dipole -/

section

noncomputable section
namespace Cavity.Dipole
open Filter intervalIntegral
open scoped Real Topology ComplexConjugate
variable {u v E s V : ℂ}

theorem paper_bore_energies (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v) :
    bore ε L k a u E = boreScale ε L a *
      (poly (k * a) 12 / 48 * ‖E‖ ^ 2 + phase E s / 2 + ‖s‖ ^ 2 / 4) ∧
    bore ε L k a v E = boreScale ε L a *
      (poly (k * a) 12 / 48 * ‖E‖ ^ 2 - phase E s / 2 + ‖s‖ ^ 2 / 4) := by
  apply bore_energies (ε := ε) (L := L) (k := k) (a := a) (hE := hE) (hs := hs)

theorem paper_imbalance (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    (bore ε L k a v E < bore ε L k a u E ↔ 0 < phase E s) ∧
    (bore ε L k a u E < bore ε L k a v E ↔ phase E s < 0) ∧
    (bore ε L k a u E = bore ε L k a v E ↔ phase E s = 0) := by
  apply imbalance (ε := ε) (L := L) (k := k) (a := a) (hE := hE) (hs := hs) (hp := hp)

theorem paper_bore_max (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * cusp (k * a) E s := by
  apply bore_max (ε := ε) (L := L) (k := k) (a := a) (hE := hE) (hs := hs) (hp := hp)

theorem paper_unique_minimum (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ≤
      max (bore ε L k a u E) (bore ε L k a v E) ∧
    (max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ↔ s = 0) := by
  apply unique_minimum (ε := ε) (L := L) (k := k) (a := a) (hE := hE) (hs := hs) (hp := hp)

variable {ε L k a η ω σ U : ℝ}

theorem paper_cusp_bound (h : Inputs ε L k a η ω σ U u v E s V) :
    1 / σ * (π * (k * a) ^ 2 / (η * (k * L))) *
      bracket (k * a) L E s V ≤ ω * U := by
  apply cusp_bound (h := h)

theorem paper_universal_ceiling (h : Inputs ε L k a η ω σ U u v E s V) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 12 := by
  apply universal_ceiling (h := h)

theorem paper_pure_ceiling (h : Inputs ε L k a η ω σ U u v E s V)
    (hpure : v = 0 ∨ u = 0) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 48 := by
  apply pure_ceiling (h := h) (hpure := hpure)

theorem paper_ceiling_ratio {t x : ℝ} (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : t ≠ 0) (hx : x ≠ 0) :
    ceiling σ η t x 48 / ceiling σ η t x 12 = poly x 12 / poly x 48 := by
  apply ceiling_ratio (t := t) (x := x) (hσ := hσ) (hη := hη) (ht := ht) (hx := hx)

theorem paper_ceiling_ratio_limit (t : ℝ → ℝ) (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : ∀ x : ℝ, x ≠ 0 → t x ≠ 0) :
    Tendsto (fun x => ceiling σ η (t x) x 48 / ceiling σ η (t x) x 12)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
  apply ceiling_ratio_limit (t := t) (hσ := hσ) (hη := hη) (ht := ht)

end Cavity.Dipole
end
end

/-! ## Weights -/

section

open MeasureTheory
namespace Cavity
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem paper_weight_lower {h f : X → ℝ} {lo : ℝ}
    (hl : ∀ᵐ x ∂μ, lo ≤ h x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (i : Integrable f μ) (iw : Integrable (fun x => h x * f x) μ) :
    lo * (∫ x, f x ∂μ) ≤ ∫ x, h x * f x ∂μ := by
  apply weight_lower (h := h) (f := f) (lo := lo) (hl := hl) (hf := hf) (i := i) (iw := iw)

theorem paper_weight_upper {h f : X → ℝ} {hi : ℝ}
    (hu : ∀ᵐ x ∂μ, h x ≤ hi) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (i : Integrable f μ) (iw : Integrable (fun x => h x * f x) μ) :
    (∫ x, h x * f x ∂μ) ≤ hi * ∫ x, f x ∂μ := by
  apply weight_upper (h := h) (f := f) (hi := hi) (hu := hu) (hf := hf) (i := i) (iw := iw)

theorem paper_graded_estimate {q e : X → ℝ} {α U : ℝ}
    (hq : ∀ᵐ x ∂μ, -q x ≤ α) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (i : Integrable e μ) (iw : Integrable (fun x => q x * e x) μ)
    (equip : (∫ x, e x ∂μ) = 2 * U) :
    -2 * α * U ≤ ∫ x, q x * e x ∂μ := by
  apply graded_estimate (q := q) (e := e) (α := α) (U := U) (hq := hq) (he := he) (i := i)
    (iw := iw) (equip := equip)

theorem paper_reentrant {h e : X → ℝ} (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (neg : (∫ x, h x * e x ∂μ) < 0) :
    ∃ x, h x < 0 ∧ 0 < e x := by
  apply reentrant (h := h) (e := e) (he := he) (neg := neg)

theorem paper_interface_zero {s t d : X → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (ht : ∀ᵐ x ∂μ, 0 ≤ t x) (hd : ∀ᵐ x ∂μ, 0 ≤ d x)
    (i : Integrable (fun x => s x * (t x + d x / (a*b))) μ) :
    (∫ x, s x * (t x + d x / (a*b)) ∂μ) = 0 ↔
      ∀ᵐ x ∂μ, 0 < s x → t x = 0 ∧ d x = 0 := by
  apply interface_zero (s := s) (t := t) (d := d) (a := a) (b := b) (ha := ha) (hb := hb) (hs := hs)
    (ht := ht) (hd := hd) (i := i)

theorem paper_peak_integral {h m : X → ℝ} {b μ₀ V : ℝ}
    (hs : ∀ᵐ x ∂μ, 0 ≤ h x) (hm : ∀ᵐ x ∂μ, μ₀ * m x ≤ b ^ 2)
    (ih : Integrable h μ) (iw : Integrable (fun x => h x * m x) μ)
    (flux : (∫ x, h x ∂μ) = 2 * V) :
    μ₀ * (∫ x, h x * m x ∂μ) ≤ 2 * V * b ^ 2 := by
  apply peak_integral (h := h) (m := m) (b := b) (μ₀ := μ₀) (V := V) (hs := hs) (hm := hm)
    (ih := ih) (iw := iw) (flux := flux)

theorem paper_volume_bound [IsFiniteMeasure μ] {z : X → ℂ} (hv : 0 < μ.real Set.univ)
    (i : Integrable (fun x => ‖z x‖) μ)
    (i2 : Integrable (fun x => ‖z x‖ ^ 2) μ)
    (_field : Integrable z μ) :
    ‖∫ x, z x ∂μ‖ ^ 2 ≤ μ.real Set.univ * (∫ x, ‖z x‖ ^ 2 ∂μ) := by
  apply volume_bound (z := z) (hv := hv) (i := i) (i2 := i2)

end Cavity
end

/-! ## Measured -/

section

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump Graded
noncomputable section
variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)
  {η k lo hi : ℝ}

theorem paper_surface_split (s : Measured v wall lo hi) :
    surfaceStress wall v.mu = Mh v wall - Eh wall := by
  apply surface_split (s := s)

theorem paper_moments (s : Measured v wall lo hi) :
    lo * M v wall ≤ Mh v wall ∧ Mh v wall ≤ hi * M v wall ∧
    lo * (∫ x, electric wall x ∂wall.surface) ≤ Eh wall ∧ 0 ≤ Eh wall := by
  apply moments (s := s)

theorem paper_radial_data (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (_trace : 0 < M v wall) :
    ∃ d : Radial η k lo hi, d.U = stored v ∧ d.M = M v wall ∧ d.Mh = Mh v wall ∧
      d.Eh = Eh wall ∧ d.J = interfaceStress layer ∧ d.grad = (∫ x, grading v x ∂v.vol) ∧
      d.G = Wall.geometric η k (stored v) (M v wall) := by
  apply radial_data (hη := hη) (hk := hk) (s := s) (r := r) (jac := jac)

theorem paper_quantum {t er R : ℝ} (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (ht : 0 < t) (her : 0 < er) (hr : hi ≤ R) :
    0 < M v wall ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 /
      (1 + lo * er / (2*t) * Wall.participation t er (stored v)
        (∫ x, electric wall x ∂wall.surface)) ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * R / 2 := by
  apply quantum (t := t) (er := er) (R := R) (hη := hη) (hk := hk) (s := s) (r := r) (jac := jac)
    (hj := hj) (hg := hg) (ht := ht) (her := her) (hr := hr)

theorem paper_liner_bound {ei eo : ℝ} (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (hg : ∀ᵐ x ∂v.vol, v.g x = 0) (hi' : 0 < ei) (hl : ei ≤ eo)
    (hin : ∀ᵐ x ∂layer.surface, layer.inside x = ei)
    (hout : ∀ᵐ x ∂layer.surface, layer.outside x = eo)
    (star : ∀ᵐ x ∂layer.surface, 0 ≤ layer.mult x none) :
    0 < M v wall ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 /
      (1 + Eh wall / (4 * stored v) + |interfaceStress layer| / (4 * stored v)) ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 := by
  apply liner_bound (ei := ei) (eo := eo) (hη := hη) (hk := hk) (s := s) (r := r) (jac := jac)
    (hg := hg) (hi' := hi') (hl := hl) (hin := hin) (hout := hout) (star := star)

end
end Cavity.Rellich
end

/-! ## Cylindrical -/

section

open MeasureTheory
namespace Cavity.Rellich
open Stress
variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)
  {η k hi : ℝ}

theorem paper_cylinder_moments (s : Measured v wall 0 hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0) :
    Mh v wall - Eh wall = 2 * longitudinal v ∧
    2 * longitudinal v + Eh wall ≤ hi * M v wall ∧ 0 ≤ Eh wall := by
  apply cylinder_moments (s := s) (r := r) (jac := jac) (hj := hj) (hg := hg)

theorem paper_form_ceiling [IsFiniteMeasure v.vol] {ε : ℝ}
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (hε : 0 < ε) (hvac : ∀ᵐ x ∂v.vol, v.eps x = ε)
    (hη : 0 < η) (hk : 0 < k) (hm : 0 < M v wall)
    (hv : 0 < v.vol.real Set.univ)
    (i : Integrable (fun x => ‖v.E x 2‖) v.vol)
    (i2 : Integrable (fun x => ‖v.E x 2‖ ^ 2) v.vol)
    (iz : Integrable (fun x => v.eps x * Complex.normSq (v.E x 2) +
        v.mu * Complex.normSq (v.H x 2)) v.vol)
    (_field : Integrable (fun x => v.E x 2) v.vol) :
    ε * ‖∫ x, v.E x 2 ∂v.vol‖ ^ 2 / (v.vol.real Set.univ * (2 * stored v)) *
      Wall.geometric η k (stored v) (M v wall) ≤ η*k*hi/2 := by
  apply form_ceiling (ε := ε) (s := s) (r := r) (jac := jac) (hj := hj) (hg := hg) (hε := hε)
    (hvac := hvac) (hη := hη) (hk := hk) (hm := hm) (hv := hv) (i := i) (i2 := i2) (iz := iz)

theorem paper_acceleration_product {ε a L x : ℝ} {A : ℂ} (standing : Bool)
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ y ∂v.vol, v.jac y = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ y ∂v.vol, v.g y = 0)
    (hη : 0 < η) (hm : 0 < M v wall) (hL : 0 < L) (ha : 0 < a)
    (hω : 0 < v.omega) (hx : 0 ≤ x) (vacuum : ε * η * v.omega = k)
    (bore : 2 / wave standing * ε * Real.pi * a^2 * L * ‖A‖^2 * Series.radial x ≤
      longitudinal v) :
    Wall.geometric η k (stored v) (M v wall) * (‖(L : ℂ) * A‖^2 / (v.omega * stored v)) ≤
      wave standing * η^2 * L * hi / (2 * Real.pi * a^2 * Series.radial x) := by
  apply acceleration_product (ε := ε) (a := a) (L := L) (x := x) (A := A) (standing := standing)
    (s := s) (r := r) (jac := jac) (hj := hj) (hg := hg) (hη := hη) (hm := hm) (hL := hL) (ha := ha)
    (hω := hω) (hx := hx) (vacuum := vacuum) (bore := bore)

theorem paper_magnetic_floor {ε a L x b c V : ℝ} {A : ℂ} (standing : Bool)
    (s : Measured v wall 0 hi) (r : Regular v wall layer ends)
    (jac : ∀ᵐ y ∂v.vol, v.jac y = cylindricalJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ y ∂v.vol, v.g y = 0)
    (hV : 0 < V) (hc : 0 < c) (hA : A ≠ 0) (vacuum : v.mu * ε * c^2 = 1)
    (bore : 2 / wave standing * ε * Real.pi * a^2 * L * ‖A‖^2 * Series.radial x ≤
      longitudinal v)
    (vacWall : ∀ᵐ y ∂wall.surface, wall.eps y = ε)
    (peak : ∀ᵐ y ∂wall.surface, v.mu * magnetic v wall y ≤ b^2)
    (hs : Integrable (support wall) wall.surface)
    (flux : (∫ y, support wall y ∂wall.surface) = 2*V) :
    2 / (wave standing * c^2) * (Real.pi*a^2*L/V) * Series.radial x +
      1 / c^2 * ((∫ y, support wall y * ‖wall.en y‖^2 ∂wall.surface) /
        (2 * V * ‖A‖^2)) ≤ b^2 / ‖A‖^2 := by
  apply magnetic_floor (ε := ε) (a := a) (L := L) (x := x) (b := b) (c := c) (V := V) (A := A)
    (standing := standing) (s := s) (r := r) (jac := jac) (hj := hj) (hg := hg) (hV := hV)
    (hc := hc) (hA := hA) (vacuum := vacuum) (bore := bore) (vacWall := vacWall) (peak := peak)
    (hs := hs) (flux := flux)

end Cavity.Rellich
end

/-! ## Wall -/

section

namespace Cavity.Wall
noncomputable section
variable {η k U M E Mh Eh lo hi R t er : ℝ}

theorem paper_frontier (hη : 0 < η) (hk : 0 < k) (hU : 0 < U) (hM : 0 < M)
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
  apply frontier (hη := hη) (hk := hk) (hU := hU) (hM := hM) (ht := ht) (her := her) (hE := hE)
    (hs := hs) (hr := hr) (mag := mag) (elec := elec) (radial := radial)

theorem paper_sphere (hη : 0 < η) (hk : 0 < k) (hU : 0 < U) (hM : 0 < M)
    (ht : 0 < t) (her : 0 < er) (radial : R * M - R * E = 4 * U) :
    η * k * R / (2 * geometric η k U M) -
      R * er / (2 * t) * participation t er U E = 1 ∧
    (E = 0 → geometric η k U M = η * k * R / 2) := by
  apply sphere (hη := hη) (hk := hk) (hU := hU) (hM := hM) (ht := ht) (her := her)
    (radial := radial)

theorem paper_form_product {z V Ez Hz : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hU : 0 < U) (hM : 0 < M) (hV : 0 < V)
    (hcs : z ^ 2 ≤ V * Ez) (hm : Mh ≤ hi * M) (he : 0 ≤ Eh)
    (hh : 0 ≤ Hz) (hr : hi ≤ R) (cyl : Mh - Eh = 2 * (Ez + Hz)) :
    z ^ 2 / (V * (2 * U)) * geometric η k U M ≤ η * k * hi / 2 ∧
    η * k * hi / 2 ≤ η * k * R / 2 := by
  apply form_product (z := z) (V := V) (Ez := Ez) (Hz := Hz) (hη := hη) (hk := hk) (hU := hU)
    (hM := hM) (hV := hV) (hcs := hcs) (hm := hm) (he := he) (hh := hh) (hr := hr) (cyl := cyl)

theorem paper_shunt_product {a L ω ε σ P Z Hz : ℝ} {A : ℂ}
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
  apply shunt_product (a := a) (L := L) (ω := ω) (ε := ε) (σ := σ) (P := P) (Z := Z) (Hz := Hz)
    (A := A) (hη := hη) (hU := hU) (hM := hM) (hL := hL) (ha := ha) (hω := hω) (hσ := hσ) (hP := hP)
    (vacuum := vacuum) (bore := bore) (hm := hm) (he := he) (hz := hz) (cyl := cyl) (hr := hr)

theorem paper_peak_bound {a L V μ ε c σ P Z Hz b A W : ℝ}
    (hV : 0 < V) (hμ : 0 < μ) (hc : 0 < c)
    (hA : 0 < A) (hσ : 0 < σ) (vacuum : μ * ε * c ^ 2 = 1)
    (bore : 2 / σ * ε * Real.pi * a ^ 2 * L * A ^ 2 * P ≤ Z)
    (peak : μ * Mh ≤ 2 * V * b ^ 2) (hz : 0 ≤ Hz)
    (cyl : Mh - ε * W = 2 * (Z + Hz)) :
    2 / (σ * c ^ 2) * (Real.pi * a ^ 2 * L / V) * P +
      1 / c ^ 2 * (W / (2 * V * A ^ 2)) ≤ b ^ 2 / A ^ 2 := by
  apply peak_bound (a := a) (L := L) (V := V) (μ := μ) (ε := ε) (c := c) (σ := σ) (P := P) (Z := Z)
    (Hz := Hz) (b := b) (A := A) (W := W) (hV := hV) (hμ := hμ) (hc := hc) (hA := hA) (hσ := hσ)
    (vacuum := vacuum) (bore := bore) (peak := peak) (hz := hz) (cyl := cyl)

end
end Cavity.Wall
end

/-! ## Shapes -/

section

noncomputable section
namespace Cavity.Shapes
open Real
open scoped Interval

theorem paper_slab_shape :
    shapeFactor lineMean slabField = 8 / π ^ 2 := by
  apply slab_shape

theorem paper_square_shape :
    shapeFactor squareMean squareField = 64 / π ^ 4 := by
  apply square_shape

variable {J₀ J₁ : ℝ → ℝ}

theorem paper_cylinder_shape (h : BesselData J₀ J₁) {j : ℝ}
    (hj : 0 < j) (hj₀ : J₀ j = 0) (hj₁ : J₁ j ≠ 0) :
    shapeFactor diskMean (fun r => J₀ (j * r)) = 4 / j ^ 2 := by
  apply cylinder_shape (h := h) (j := j) (hj := hj) (hj₀ := hj₀) (hj₁ := hj₁)

theorem paper_cg_relative_ratio
    {C G η k s U W N Z A : ℝ}
    (hη : 0 < η) (hk : 0 < k) (hs : 0 < s) (hU : 0 < U)
    (hwall : s * (W - N) = 2 * (Z + A))
    (hN : N = 0) (hA : A = 0) (hZ : Z = 2 * U)
    (hG : G * W = 2 * η * k * U) :
    C * G / (η * k * s / 2) = C := by
  apply cg_relative_ratio (C := C) (G := G) (η := η) (k := k) (s := s) (U := U) (W := W) (N := N)
    (Z := Z) (A := A) (hη := hη) (hk := hk) (hs := hs) (hU := hU) (hwall := hwall) (hN := hN)
    (hA := hA) (hZ := hZ) (hG := hG)

end Cavity.Shapes
end
end

/-! ## Axion -/

section

namespace Cavity.Axion
open scoped RealInnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace HodgeData
variable {w : F} (d : HodgeData w)
end HodgeData
namespace Spectrum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable (s : Spectrum E F)

theorem paper_hasSum_formFactor : HasSum s.formFactor 1 := by
  apply hasSum_formFactor

theorem paper_moment_minimum (K : Submodule ℝ F)
    (hw : ∀ k ∈ K, ⟪s.w, k⟫ = 0) :
    IsLeast (trialEnergies s.w K) (s.moment * (s.c ^ 2 * s.V)) := by
  apply moment_minimum (K := K) (hw := hw)

variable (d : HodgeData s.w)

theorem paper_moment_deficit :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) -
      ‖d.grad‖ ^ 2 / (s.c ^ 2 * s.V) - ‖d.harm‖ ^ 2 / (s.c ^ 2 * s.V) := by
  apply moment_deficit

theorem paper_moment_le : s.moment ≤ d.Izz / (4 * s.c ^ 2 * s.V) := by
  apply moment_le

theorem paper_moment_eq_ceiling_iff_revolution (Revolves : Prop)
    (hrev : d.grad = 0 ↔ Revolves) :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) ↔
      Revolves ∧ ∀ m ∈ d.M, ⟪d.H₀, m⟫ = 0 := by
  apply moment_eq_ceiling_iff_revolution (Revolves := Revolves) (hrev := hrev)

theorem paper_lowest_mode_bound (hbright : 0 < s.formFactor 0) :
    0 < 4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ∧
    4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ≤ s.ω 0 ^ 2 := by
  apply lowest_mode_bound (hbright := hbright)

end Spectrum
end Cavity.Axion
end

/-! ## Multiplet -/

section

namespace Cavity.Multiplet
noncomputable section
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
section Finite
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem paper_sum_formFactor_basis_independent
    (b : OrthonormalBasis ι ℂ E) (d : OrthonormalBasis κ ℂ E)
    (V : ℝ) (z : E)
    (_volume : 0 < V) :
    ∑ i, formFactor V (b i) z = ∑ j, formFactor V (d j) z := by
  apply sum_formFactor_basis_independent (b := b) (d := d) (V := V) (z := z)

theorem paper_positive_multiplet (b : OrthonormalBasis ι ℂ E)
    {V : ℝ} (hV : 0 < V) (z : E)
    (hpos : 0 < ∑ i, formFactor V (b i) z) :
    ‖bright z‖ = 1 ∧
    formFactor V (bright z) z = ∑ i, formFactor V (b i) z ∧
    ∀ x : E, ‖x‖ = 1 →
      formFactor V x z = ∑ i, formFactor V (b i) z →
      ∃ a : ℂ, ‖a‖ = 1 ∧ x = a • bright z := by
  apply positive_multiplet (b := b) (V := V) (hV := hV) (z := z) (hpos := hpos)

end Finite

theorem paper_degenerate_block_bound
    (C ω : ℕ → ℝ) (s : Finset ℕ) {c V Izz ω₀ M : ℝ}
    (hc : 0 < c) (hV : 0 < V) (hI : 0 < Izz)
    (hC : ∀ n, 0 ≤ C n) (hω : ∀ n, 0 < ω n)
    (hdeg : ∀ n ∈ s, ω n = ω₀)
    (hsum : HasSum (fun n => C n / ω n ^ 2) M)
    (hceil : M ≤ Izz / (4 * c ^ 2 * V)) :
    4 * c ^ 2 * V / Izz * (∑ n ∈ s, C n) ≤ ω₀ ^ 2 := by
  apply degenerate_block_bound (C := C) (ω := ω) (s := s) (c := c) (V := V) (Izz := Izz) (ω₀ := ω₀)
    (M := M) (hc := hc) (hV := hV) (hI := hI) (hC := hC) (hω := hω) (hdeg := hdeg) (hsum := hsum)
    (hceil := hceil)

section Spectral

theorem paper_hasSum_formFactor (b : HilbertBasis ℕ ℂ E)
    (z : E) {V : ℝ} (hV : 0 < V) (hz : ‖z‖ ^ 2 = V) :
    HasSum (fun n => formFactor V (b n) z) 1 := by
  apply hasSum_formFactor (b := b) (z := z) (V := V) (hV := hV) (hz := hz)

theorem paper_hasSum_inverse_moment
    {W : Type*} [NormedAddCommGroup W]
    (b : HilbertBasis ℕ ℂ E) (z u : E) (w : W) (ω : ℕ → ℝ)
    {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (hω : ∀ n, 0 < ω n)
    (hcoeff : ∀ n, ⟪b n, u⟫ = ⟪b n, z⟫ / (((ω n / c) ^ 2 : ℝ) : ℂ))
    (henergy : (⟪z, u⟫).re = ‖w‖ ^ 2) :
    HasSum (fun n => formFactor V (b n) z / ω n ^ 2)
      (‖w‖ ^ 2 / (c ^ 2 * V)) := by
  apply hasSum_inverse_moment (W := W) (b := b) (z := z) (u := u) (w := w) (ω := ω) (c := c)
    (V := V) (hc := hc) (hV := hV) (hω := hω) (hcoeff := hcoeff) (henergy := henergy)

end Spectral
end
end Cavity.Multiplet
end

/-! ## Geometry -/

section

open Real
open scoped RealInnerProductSpace
namespace Cavity.Axion.Spectrum
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (s : Spectrum E F) (d : HodgeData s.w)

theorem paper_no_deficit (hg : d.grad = 0) (hm : d.M = ⊥) :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) := by
  apply no_deficit (hg := hg) (hm := hm)

theorem paper_cylinder {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = s.V * R^2 / 2) :
    s.moment = R^2 / (8 * s.c ^ 2) := by
  apply cylinder (R := R) (hg := hg) (hm := hm) (inertia := inertia)

theorem paper_sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = 2 * s.V * R^2 / 5) :
    s.moment = R^2 / (10 * s.c ^ 2) := by
  apply sphere (R := R) (hg := hg) (hm := hm) (inertia := inertia)

theorem paper_prism {L area torsion : ℝ} (hl : 0 < L) (ha : 0 < area)
    (volume : s.V = L * area) (hm : d.M = ⊥)
    (warping : ‖d.H₀ - d.grad‖ ^ 2 = L * torsion / 4) :
    s.moment = torsion / (4 * s.c ^ 2 * area) := by
  apply prism (L := L) (area := area) (torsion := torsion) (hl := hl) (ha := ha) (volume := volume)
    (hm := hm) (warping := warping)

theorem paper_projection_formula (v : F) (hv : v ∈ d.M)
    (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v) (hn : v ≠ 0) :
    ‖d.harm‖ ^ 2 = ⟪d.H₀, v⟫ ^ 2 / ‖v‖ ^ 2 := by
  apply projection_formula (v := v) (hv := hv) (hs := hs) (hn := hn)

theorem paper_coax {a R L : ℝ} (ha : 0 < a) (hr : a < R) (hl : 0 < L)
    (v : F) (hv : v ∈ d.M) (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v)
    (hg : d.grad = 0) (volume : s.V = π * L * (R^2 - a^2))
    (inertia : d.Izz = s.V * (R^2 + a^2) / 2)
    (pairing : ⟪d.H₀, v⟫ = π * L * (R^2 - a^2) / 2)
    (norm : ‖v‖ ^ 2 = 2 * π * L * Real.log (R/a)) :
    s.moment = (R^2 + a^2) / (8 * s.c^2) -
      (R^2 - a^2) / (8 * s.c^2 * Real.log (R/a)) ∧
    s.moment < d.Izz / (4 * s.c^2 * s.V) ∧
    d.Izz / (4 * s.c^2 * s.V) = (R^2 + a^2) / (8 * s.c^2) := by
  apply coax (a := a) (R := R) (L := L) (ha := ha) (hr := hr) (hl := hl) (v := v) (hv := hv)
    (hs := hs) (hg := hg) (volume := volume) (inertia := inertia) (pairing := pairing)
    (norm := norm)

end Cavity.Axion.Spectrum
end

/-! ## Annulus -/

section

namespace Cavity.Annulus
open Real
open scoped Interval RealInnerProductSpace

theorem paper_integrals {a R : ℝ} (ha : 0 < a) (hr : a < R) :
    (∫ r in a..R, r) = (R^2-a^2)/2 ∧
    (∫ r in a..R, r * r^2) = (R^4-a^4)/4 ∧
    (∫ r in a..R, r * (r/2) * (1/r)) = (R^2-a^2)/4 ∧
    (∫ r in a..R, r * (1/r)^2) = Real.log (R/a) := by
  apply integrals (a := a) (R := R) (ha := ha) (hr := hr)

theorem paper_deficit {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Axion.Spectrum E F) (d : Axion.HodgeData s.w)
    {a R L : ℝ} (ha : 0 < a) (hr : a < R) (hl : 0 < L)
    (v : F) (hv : v ∈ d.M) (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v)
    (hg : d.grad = 0) (volume : s.V = 2 * π * L * ∫ r in a..R, r)
    (inertia : d.Izz = 2 * π * L * ∫ r in a..R, r * r^2)
    (pairing : ⟪d.H₀, v⟫ = 2 * π * L * ∫ r in a..R, r * (r/2) * (1/r))
    (norm : ‖v‖ ^ 2 = 2 * π * L * ∫ r in a..R, r * (1/r)^2) :
    s.moment = (R^2+a^2)/(8 * s.c^2) - (R^2-a^2)/(8*s.c^2*Real.log (R/a)) ∧
    s.moment < d.Izz / (4 * s.c^2 * s.V) := by
  apply deficit (E := E) (F := F) (s := s) (d := d) (a := a) (R := R) (L := L) (ha := ha) (hr := hr)
    (hl := hl) (v := v) (hv := hv) (hs := hs) (hg := hg) (volume := volume) (inertia := inertia)
    (pairing := pairing) (norm := norm)

end Cavity.Annulus
end

/-! ## Inertia -/

section

namespace Cavity.Inertia
open Real

theorem paper_circular (L R : ℝ) :
    2 * π * L * (∫ r in (0:ℝ)..R, r) = π * L * R^2 ∧
    2 * π * L * (∫ r in (0:ℝ)..R, r^3) = π * L * R^4 / 2 := by
  apply circular (L := L) (R := R)

theorem paper_sections (R : ℝ) :
    π * (∫ z in -R..R, R^2 - z^2) = 4 * π * R^3 / 3 ∧
    π/2 * (∫ z in -R..R, (R^2 - z^2)^2) = 8 * π * R^5 / 15 := by
  apply sections (R := R)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (s : Axion.Spectrum E F) (d : Axion.HodgeData s.w)

theorem paper_cylinder {L R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = 2 * π * L * ∫ r in (0:ℝ)..R, r)
    (moment : d.Izz = 2 * π * L * ∫ r in (0:ℝ)..R, r^3) :
    s.moment = R^2/(8*s.c^2) := by
  apply cylinder (L := L) (R := R) (hg := hg) (hm := hm) (vol := vol) (moment := moment)

theorem paper_sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = π * (∫ z in -R..R, R^2 - z^2))
    (moment : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2)) :
    s.moment = R^2/(10*s.c^2) := by
  apply sphere (R := R) (hg := hg) (hm := hm) (vol := vol) (moment := moment)

theorem paper_concentric_shell {a R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (volume : s.V = π * (∫ z in -R..R, R^2 - z^2) - π * (∫ z in -a..a, a^2 - z^2))
    (inertia : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2) -
      π/2 * (∫ z in -a..a, (a^2 - z^2)^2)) :
    s.moment = (R^5-a^5)/(10*s.c^2*(R^3-a^3)) := by
  apply concentric_shell (a := a) (R := R) (hg := hg) (hm := hm) (volume := volume)
    (inertia := inertia)

end Cavity.Inertia
end

/-! ## Inductance -/

section

namespace Cavity.Inductance
open scoped RealInnerProductSpace
variable {V H W K : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {μ : ℝ} {C : V →ₗ[ℝ] H} {D : W →ₗ[ℝ] K}
namespace IsWeakSolution
variable {J F A B : V}

theorem paper_isGreatest_primal (hA : IsWeakSolution μ C J A) (hμ : 0 < μ) :
    IsGreatest (Set.range (primal μ C J)) ⟪J, A⟫ := by
  apply isGreatest_primal (hA := hA) (hμ := hμ)

theorem paper_reciprocity (hA : IsWeakSolution μ C J A) (hμ : 0 < μ)
    (hB : IsWeakSolution μ C F B) :
    ⟪J, B⟫ = ⟪F, A⟫ := by
  apply reciprocity (hA := hA) (hμ := hμ) (hB := hB)

end IsWeakSolution
namespace CurlExtension
variable (E : CurlExtension C D)
variable {j a : V} {J A : W}

theorem paper_monotonicity (hμ : 0 < μ) (hp : E.PreservesPairing j J)
    (ha : IsWeakSolution μ C j a) (hA : IsWeakSolution μ D J A) :
    ⟪j, a⟫ ≤ ⟪J, A⟫ := by
  apply monotonicity (hμ := hμ) (hp := hp) (ha := ha) (hA := hA)

variable {cutoff : W →ₗ[ℝ] V}
variable {j₁ j₂ a₁ a₂ : V} {J₁ J₂ A₁ A₂ : W}

theorem paper_extend_difference
    (ha₁ : IsWeakSolution μ C j₁ a₁) (ha₂ : IsWeakSolution μ C j₂ a₂)
    (hp₁ : E.PreservesPairing j₁ J₁) (hp₂ : E.PreservesPairing j₂ J₂)
    (hloc : E.Localized cutoff (a₁ - a₂) (J₁ - J₂)) :
    IsWeakSolution μ D (J₁ - J₂) (E.extend (a₁ - a₂)) := by
  apply extend_difference (ha₁ := ha₁) (ha₂ := ha₂) (hp₁ := hp₁) (hp₂ := hp₂) (hloc := hloc)

theorem paper_radius_independence {R : ℝ} (hμ : 0 < μ)
    (j a : Set.Ioo (0 : ℝ) R → V) (J A : Set.Ioo (0 : ℝ) R → W)
    (ha : ∀ r, IsWeakSolution μ C (j r) (a r))
    (hA : ∀ r, IsWeakSolution μ D (J r) (A r))
    (hp : ∀ r, E.PreservesPairing (j r) (J r))
    (hloc : ∀ r s : Set.Ioo (0 : ℝ) R, r < s →
      ∃ P : W →ₗ[ℝ] V, E.Localized P (a r - a s) (J r - J s))
    (r s : Set.Ioo (0 : ℝ) R) :
    ⟪J r, A r⟫ - ⟪j r, a r⟫ = ⟪J s, A s⟫ - ⟪j s, a s⟫ := by
  apply radius_independence (R := R) (hμ := hμ) (j := j) (a := a) (J := J) (A := A) (ha := ha)
    (hA := hA) (hp := hp) (hloc := hloc) (r := r) (s := s)

end CurlExtension
end Cavity.Inductance
end

/-! ## PipeEnergy -/

section

namespace Cavity.PipeEnergy
noncomputable section
open Real Filter
open scoped Topology

theorem paper_monopole_matching (μ b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    monoIn μ b ρ b = monoOut μ ρ b ∧
    deriv (monoIn μ b ρ) b = deriv (monoOut μ ρ) b := by
  apply monopole_matching (μ := μ) (b := b) (ρ := ρ) (hb := hb) (hbρ := hbρ)

theorem paper_dipole_matching (μ b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    dipIn μ b ρ b = dipOut μ ρ b ∧
    deriv (dipIn μ b ρ) b = deriv (dipOut μ ρ) b := by
  apply dipole_matching (μ := μ) (b := b) (ρ := ρ) (hb := hb) (hbρ := hbρ)

theorem paper_exterior_agreement (μ b₁ b₂ ρ r θ : ℝ)
    (hb₁ : 0 < b₁) (h₁₂ : b₁ < b₂) (hb₂ρ : b₂ < ρ) (hr : b₂ ≤ r) :
    monopole μ b₁ ρ r = monopole μ b₂ ρ r ∧
    dipole μ b₁ ρ r = dipole μ b₂ ρ r ∧
    dipoleZ μ b₁ ρ r θ = dipoleZ μ b₂ ρ r θ := by
  apply exterior_agreement (μ := μ) (b₁ := b₁) (b₂ := b₂) (ρ := ρ) (r := r) (θ := θ) (hb₁ := hb₁)
    (h₁₂ := h₁₂) (hb₂ρ := hb₂ρ) (hr := hr)

theorem paper_wall_zero (μ b ρ θ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    monopole μ b ρ ρ = 0 ∧ dipole μ b ρ ρ = 0 ∧ dipoleZ μ b ρ ρ θ = 0 := by
  apply wall_zero (μ := μ) (b := b) (ρ := ρ) (θ := θ) (hb := hb) (hbρ := hbρ)

theorem paper_monoIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (_radius : 0 < ρ) :
    negRadial 0 (monoIn μ b ρ) r = μ / (π * b ^ 2) := by
  apply monoIn_poisson (μ := μ) (b := b) (ρ := ρ) (r := r) (hb := hb) (hr := hr)

theorem paper_monoOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 0 (monoOut μ ρ) r = 0 := by
  apply monoOut_poisson (μ := μ) (ρ := ρ) (r := r) (hρ := hρ) (hr := hr)

theorem paper_dipIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipIn μ b ρ) r = μ * (4 * r / (π * b ^ 4)) := by
  apply dipIn_poisson (μ := μ) (b := b) (ρ := ρ) (r := r) (hb := hb) (hρ := hρ) (hr := hr)

theorem paper_dipOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipOut μ ρ) r = 0 := by
  apply dipOut_poisson (μ := μ) (ρ := ρ) (r := r) (hρ := hρ) (hr := hr)

theorem paper_monopole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (_hbρ : b < ρ) :
    (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * monopole μ b ρ r) =
      μ * L / (2 * π) * (Real.log (ρ / b) + 1 / 4) := by
  apply monopole_pairing (μ := μ) (L := L) (b := b) (ρ := ρ) (hb := hb) (_hbρ := _hbρ)

theorem paper_dipole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * dipole μ b ρ r) =
      μ * L / (2 * π) * (4 / (3 * b ^ 2) - 1 / ρ ^ 2) := by
  apply dipole_pairing (μ := μ) (L := L) (b := b) (ρ := ρ) (hb := hb) (hbρ := hbρ)

end
end Cavity.PipeEnergy
end

/-! ## HOM -/

section

open Filter Real Set
open scoped Topology RealInnerProductSpace
namespace Cavity.HOM
noncomputable section

theorem paper_spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ℕ ℝ E) (j a : E)
    (μ : ℝ) (κ : ℕ → ℝ)
    (coeff : ∀ n, ⟪e n,a⟫ = μ * ⟪e n,j⟫ / κ n ^ 2)
    (_modes : ∀ n, 0 < κ n) :
    HasSum (fun n => μ * ⟪j,e n⟫ ^ 2 / κ n ^ 2) ⟪j,a⟫ := by
  apply spectral (E := E) (e := e) (j := j) (a := a) (μ := μ) (κ := κ) (coeff := coeff)

theorem paper_shunt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ℕ ℝ E) (j a : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (_hc : 0 < c) (hε : 0 < ε) (vac : μ * ε * c ^ 2 = 1)
    (coeff : ∀ n, ⟪e n,a⟫ = μ * ⟪e n,j⟫ / (ω n / c) ^ 2) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n) (2 * ⟪j,a⟫) := by
  apply shunt (E := E) (e := e) (j := j) (a := a) (μ := μ) (ε := ε) (c := c) (ω := ω) (hω := hω)
    (_hc := _hc) (hε := hε) (vac := vac) (coeff := coeff)

namespace Family
variable {a μ : ℝ} {V H W K Z T : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (p : Family a μ V H W K Z T)

theorem paper_constant {b r : ℝ} (hb : b ∈ Ioo 0 a) (hr : r ∈ Ioo 0 a) :
    p.excess b = p.excess r := by
  apply constant (b := b) (r := r) (hb := hb) (hr := hr)

theorem paper_monopole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * log (R/a) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  apply monopole (b := b) (R := R) (L := L) (hb := hb) (ha := ha) (smallPair := smallPair)
    (largePair := largePair)

theorem paper_dipole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * (1 / a ^ 2 - 1 / R ^ 2) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  apply dipole (b := b) (R := R) (L := L) (hb := hb) (ha := ha) (smallPair := smallPair)
    (largePair := largePair)

theorem paper_spectral_limit (cell pipe : ℝ → ℕ → ℝ)
    (hc : ∀ b ∈ Ioo 0 a, HasSum (cell b) (2 * ⟪p.J b,p.cell b⟫))
    (hp : ∀ b ∈ Ioo 0 a, HasSum (pipe b) (2 * ⟪p.j b,p.small b⟫))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    Tendsto (fun b => (∑' n, (cell b n - pipe b n)) / 2) (𝓝[>] 0) (𝓝 (p.excess r)) := by
  apply spectral_limit (cell := cell) (pipe := pipe) (hc := hc) (hp := hp) (r := r) (hr := hr)

end Family
end
end Cavity.HOM
end

/-! ## Graded -/

section

namespace Cavity.Graded
open Filter Topology
variable {η k hmin hmax : ℝ}
namespace Radial
variable (s : Radial η k hmin hmax)

theorem paper_piecewise_D (hflat : s.grad = 0)
    (_trace : 0 < s.M) :
    s.D = 1 - s.J / (4 * s.U) + s.Eh / (4 * s.U) := by
  apply piecewise_D (hflat := hflat)

theorem paper_D_nonneg (hm : 0 ≤ s.M)
    (_trace : 0 < s.M) : 0 ≤ s.D := by
  apply D_nonneg (hm := hm)

theorem paper_D_pos (hm : 0 < s.M) (hh : 0 < hmin) : 0 < s.D := by
  apply D_pos (hm := hm) (hh := hh)

theorem paper_enclosure (hd : 0 < s.D) :
    η * k * hmin / 2 / s.D ≤ s.G ∧ s.G ≤ η * k * hmax / 2 / s.D := by
  apply enclosure (hd := hd)

theorem paper_core_necessary (hflat : s.grad = 0) (hg : η * k * hmax / 2 < s.G) :
    s.Eh < s.J ∧ 0 < s.J := by
  apply core_necessary (hflat := hflat) (hg := hg)

theorem paper_strict_liner (hflat : s.grad = 0) (hj : s.J < 0) :
    s.G ≤ η * k * hmax / 2 / s.D ∧ η * k * hmax / 2 / s.D < η * k * hmax / 2 := by
  apply strict_liner (hflat := hflat) (hj := hj)

theorem paper_sidewall (hm : 0 < s.M) {Mcap Gtotal : ℝ} (hc : 0 ≤ Mcap)
    (ht : Gtotal = 2 * η * k * s.U / (s.M + Mcap)) : Gtotal ≤ s.G := by
  apply sidewall (hm := hm) (Mcap := Mcap) (Gtotal := Gtotal) (hc := hc) (ht := ht)

theorem paper_graded {α : ℝ} (ha : α ∈ Set.Ico (0 : ℝ) 2)
    (hj : s.J = 0) (hgrad : -2 * α * s.U ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 / (1 - α / 2) := by
  apply graded (α := α) (ha := ha) (hj := hj) (hgrad := hgrad)

theorem paper_graded_zero (hj : s.J = 0) (hgrad : 0 ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 := by
  apply graded_zero (hj := hj) (hgrad := hgrad)

end Radial
namespace Layers
variable {s : Radial η k hmin hmax} (L : Layers s)

theorem paper_liner_sign (hl : L.ein ≤ L.eout) : s.J ≤ 0 := by
  apply liner_sign (hl := hl)

theorem paper_core_sign (hc : L.eout ≤ L.ein)
    (_trace : 0 < s.M) : 0 ≤ s.J := by
  apply core_sign (hc := hc)

theorem paper_liner_strict_iff (hl : L.ein < L.eout) : s.J < 0 ↔ 0 < L.A := by
  apply liner_strict_iff (hl := hl)

theorem paper_liner_D (hl : L.ein ≤ L.eout) :
    s.D = 1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U) := by
  apply liner_D (hl := hl)

theorem paper_liner (hl : L.ein ≤ L.eout) :
    0 < s.M ∧
    s.G ≤ η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ∧
    η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ≤
      η * k * hmax / 2 := by
  apply liner (hl := hl)

theorem paper_outer (hl : L.ein ≤ L.eout) {Rout : ℝ} (hr : hmax ≤ Rout) :
    s.G ≤ η * k * Rout / 2 := by
  apply outer (hl := hl) (Rout := Rout) (hr := hr)

theorem paper_loss_floor (hl : L.ein ≤ L.eout) {Rs tanδ p : ℝ}
    (hr : 0 < Rs) (ht : 0 < tanδ) (hp : 0 ≤ p) :
    2 * Rs / (η * k * hmax) ≤ p * tanδ + 2 * Rs / (η * k * hmax) ∧
    p * tanδ + 2 * Rs / (η * k * hmax) ≤ p * tanδ + Rs / s.G := by
  apply loss_floor (hl := hl) (Rs := Rs) (tanδ := tanδ) (p := p) (hr := hr) (ht := ht) (hp := hp)

end Layers

theorem paper_growth {ι : Type*} {l : Filter ι} {freq lo hi : ι → ℝ} {c : ℝ}
    (m : ∀ i, Radial η (freq i) (lo i) (hi i))
    (hη : 0 < η) (hc : 0 < c) (hk : ∀ i, c ≤ freq i * lo i)
    (hm : ∀ i, 0 < (m i).M) (hd : Tendsto (fun i => (m i).D) l (𝓝 0)) :
    Tendsto (fun i => (m i).G) l atTop := by
  apply growth (ι := ι) (l := l) (freq := freq) (lo := lo) (hi := hi) (c := c) (m := m) (hη := hη)
    (hc := hc) (hk := hk) (hm := hm) (hd := hd)

section Spectrum
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Rs tanδ : ℝ} {p : V → ℝ} {T : V →ₗ[ℂ] V}

theorem paper_LinerModes_rayleigh_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) (x : V) (hx : ‖x‖ = 1) :
    (inner ℂ x (T x)).im = 0 ∧
    p x * tanδ + 2 * Rs / (η * k * hmax) ≤ (inner ℂ x (T x)).re := by
  apply LinerModes.rayleigh_floor (modes := modes) (hr := hr) (ht := ht) (x := x) (hx := hx)

theorem paper_LinerModes_eigenvalue_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) {z : ℂ} (hz : Module.End.HasEigenvalue T z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ T x = z • x ∧
      p x * tanδ + 2 * Rs / (η * k * hmax) ≤ z.re := by
  apply LinerModes.eigenvalue_floor (modes := modes) (hr := hr) (ht := ht) (z := z) (hz := hz)

end Spectrum
end Cavity.Graded
end

/-! ## CoreSphere -/

section

open Real Set Filter
open scoped Topology
namespace Cavity.CoreSphere
noncomputable section

theorem paper_profile_deriv {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (profile k) (slope k r) r := by
  apply profile_deriv (k := k) (r := r) (hk := hk) (hr := hr)

theorem paper_radial_equation {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (slope k) (-(k^2 - 2 / r^2) * profile k r) r := by
  apply radial_equation (k := k) (r := r) (hk := hk) (hr := hr)

theorem paper_regular_center (k : ℝ) : profile k 0 = 0 ∧
    Tendsto (profile k) (𝓝 0) (𝓝 0) := by
  apply regular_center (k := k)

theorem paper_matching :
    -profile (2*π) 1 = 1 ∧ profile π 1 = 1 ∧
    -slope (2*π) 1 = slope π 1 := by
  apply matching

theorem paper_outer_zero : ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 := by
  apply outer_zero

theorem paper_trace_integral :
    (2 * π) * (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ) = 8 * π / 3 := by
  apply trace_integral

theorem paper_exceeds {R η U M : ℝ} (hη : 0 < η) (hm : 0 < M)
    (radial : R * M + (4 - 1) * ((2 * π) *
      (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ)) = 4 * U) :
    η * π * R / 2 < 2 * η * π * U / M := by
  apply exceeds (R := R) (η := η) (U := U) (M := M) (hη := hη) (hm := hm) (radial := radial)

theorem paper_matched_radius :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      -profile (2*π) 1 = profile π 1 ∧ -slope (2*π) 1 = slope π 1 ∧
      ∀ η U M : ℝ, 0 < η → 0 < M → R * M + 8 * π = 4 * U →
        0 < U ∧ η * π * R / 2 < 2 * η * π * U / M := by
  apply matched_radius

end
end Cavity.CoreSphere
end

/-! ## SphericalEnergy -/

section

namespace Cavity.CoreSphere
open Real Set
noncomputable section

theorem paper_primitive_deriv {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (primitive k) (2 * k^2 * profile k r ^ 2) r := by
  apply primitive_deriv (k := k) (r := r) (hk := hk) (hr := hr)

theorem paper_primitive_boundary {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    primitive k r = r * (slope k r ^ 2 + (k^2 - 2/r^2) * profile k r ^ 2)
      - profile k r * slope k r := by
  apply primitive_boundary (k := k) (r := r) (hk := hk) (hr := hr)

theorem paper_radial_integral {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * k ^ 2 * (∫ r in a..b, profile k r ^ 2) = primitive k b - primitive k a := by
  apply radial_integral (k := k) (a := a) (b := b) (hk := hk) (ha := ha) (hab := hab)

theorem paper_interface :
    primitive (2*π) 1 - primitive π 1 = 3 * π ^ 2 := by
  apply interface

theorem paper_boundary_positive {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    0 < wallEnergy R := by
  apply boundary_positive (R := R) (hr := hr) (hz := hz)

theorem paper_radial_balance {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    R * wallEnergy R + 8 * π = 4 * bulkEnergy R := by
  apply radial_balance (R := R) (hr := hr) (hz := hz)

theorem paper_improvement :
    ∃ R, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      0 < wallEnergy R ∧ 0 < bulkEnergy R ∧
      R * wallEnergy R + 8 * π = 4 * bulkEnergy R ∧
      ∀ η : ℝ, 0 < η → η * π * R / 2 < 2 * η * π * bulkEnergy R / wallEnergy R := by
  apply improvement

end
end Cavity.CoreSphere
end

