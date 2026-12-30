-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

section

/-! Harmonic energy accounting for a Floquet cell. The analytic Parseval
input concerns the bore alone. It makes no claim about the stored energy. -/

namespace Cavity

abbrev Index := ℤ × ℤ

/-- We use one copy per field. Each value is the integrated harmonic energy,
including the material constant and the time averaging factor. -/
structure Spectrum where
  mode : Index → ℝ
  nonneg : ∀ i, 0 ≤ mode i
  bore : ℝ
  parseval : HasSum mode bore
  exterior : ℝ
  exterior_nonneg : 0 ≤ exterior

noncomputable def Spectrum.total (p : Spectrum) : ℝ := p.bore + p.exterior

/-- The two cases distinguish phases zero and π. -/
def partner (antiperiodic : Bool) (i : Index) : Index :=
  (-i.1, -i.2 - if antiperiodic then 1 else 0)

noncomputable def axial (phase period : ℝ) (i : Index) : ℝ :=
  (phase + 2 * Real.pi * i.2) / period

/-- Electric and magnetic Floquet data of one mode. The last equality
is the integrated Green pairing after substituting both curl equations. -/
structure Cell where
  electric : Spectrum
  magnetic : Spectrum
  omega : ℝ
  positive : 0 < omega
  green : omega * magnetic.total = omega * electric.total

noncomputable def Cell.energy (m : Cell) : ℝ := m.electric.total + m.magnetic.total

end Cavity

end
section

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

/-- Twice the magnetic variational functional. -/
noncomputable def primal (μ : ℝ) (C : V →ₗ[ℝ] H) (J A : V) : ℝ :=
  2 * ⟪J, A⟫ - ‖C A‖ ^ 2 / μ

/-- The magnetostatic weak equation against every admissible test field. -/
def IsWeakSolution (μ : ℝ) (C : V →ₗ[ℝ] H) (J A : V) : Prop :=
  ∀ B : V, ⟪C A, C B⟫ = μ * ⟪J, B⟫

variable {μ : ℝ} {C : V →ₗ[ℝ] H} {D : W →ₗ[ℝ] K}

namespace IsWeakSolution

variable {J F A B : V}

end IsWeakSolution

/-- Extension of admissible potentials commutes with an isometric
extension of their curls. For nested PEC domains these are zero extensions. -/
structure CurlExtension (C : V →ₗ[ℝ] H) (D : W →ₗ[ℝ] K) where
  extend : V →ₗ[ℝ] W
  extendCurl : H →ₗᵢ[ℝ] K
  commutes : ∀ A : V, D (extend A) = extendCurl (C A)

namespace CurlExtension

variable (E : CurlExtension C D)
variable {j a : V} {J A : W}

/-- The two source representations give the same pairing on extended tests. -/
def PreservesPairing (j : V) (J : W) : Prop :=
  ∀ b : V, ⟪J, E.extend b⟫ = ⟪j, b⟫

/-!
For the radius comparison, take `d` to be the difference of the two
inner pipe potentials and `F` the difference of the two cell currents.

The analytic support input is expressed by `Localized`. A cutoff sends
a cell test to an admissible pipe test agreeing with it near the supports
of the extended curl of `d` and of `F`. The residual test therefore pairs
to zero separately with the extended curl and with the source.

In the pipe application the exterior formulas coincide beyond the larger
beam radius. Establishing that support property and constructing the
cutoff in the periodic H(curl) spaces are the analytic hypotheses here.
-/

/-- The two support consequences needed to transfer a weak equation. -/
def Localized (cutoff : W →ₗ[ℝ] V) (d : V) (F : W) : Prop :=
  (∀ B : W, ⟪D (E.extend d), D (B - E.extend (cutoff B))⟫ = 0) ∧
  (∀ B : W, ⟪F, B - E.extend (cutoff B)⟫ = 0)

variable {cutoff : W →ₗ[ℝ] V}

variable {j₁ j₂ a₁ a₂ : V} {J₁ J₂ A₁ A₂ : W}

end CurlExtension
end Cavity.Inductance

end
section

namespace Cavity.PipeEnergy

noncomputable section

open Real Filter
open scoped Topology

/- The potentials are normalized to unit monopole current and unit dipole
   moment. The dipole radial coefficient is separated from its angular factor. -/

def monoIn (μ b ρ r : ℝ) : ℝ :=
  μ / (2 * π) * (Real.log (ρ / b) + 1 / 2 - r ^ 2 / (2 * b ^ 2))

def monoOut (μ ρ r : ℝ) : ℝ :=
  μ / (2 * π) * Real.log (ρ / r)

def dipIn (μ b ρ r : ℝ) : ℝ :=
  μ / (2 * π) * r * (2 / b ^ 2 - 1 / ρ ^ 2 - r ^ 2 / b ^ 4)

def dipOut (μ ρ r : ℝ) : ℝ :=
  μ / (2 * π) * (1 / r - r / ρ ^ 2)

def monopole (μ b ρ r : ℝ) : ℝ :=
  if r ≤ b then monoIn μ b ρ r else monoOut μ ρ r

def dipole (μ b ρ r : ℝ) : ℝ :=
  if r ≤ b then dipIn μ b ρ r else dipOut μ ρ r

def dipoleZ (μ b ρ r θ : ℝ) : ℝ :=
  dipole μ b ρ r * Real.cos θ

def monoInD (μ b r : ℝ) : ℝ :=
  μ / (2 * π) * (-r / b ^ 2)

def monoOutD (μ r : ℝ) : ℝ :=
  μ / (2 * π) * (-1 / r)

def dipInD (μ b ρ r : ℝ) : ℝ :=
  μ / (2 * π) * (2 / b ^ 2 - 1 / ρ ^ 2 - 3 * r ^ 2 / b ^ 4)

def dipOutD (μ ρ r : ℝ) : ℝ :=
  μ / (2 * π) * (-1 / r ^ 2 - 1 / ρ ^ 2)

/-- The negative transverse Laplacian on the radial coefficient of cos (m θ). -/
def negRadial (m : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(deriv (deriv f) r + deriv f r / r - (m : ℝ) ^ 2 * f r / r ^ 2)

end

end Cavity.PipeEnergy

end
section

namespace Cavity.Stress

noncomputable section

open scoped ComplexConjugate

/-!
Part (C) of the Master Lemma, pointwise algebra on first jets.

All field values and derivatives are evaluated at a single point away from
the dielectric interface. The convention for field derivatives is
`D k i = ∂ₖ Fᵢ`. The real permittivity has gradient `g`, and the real
permeability is constant. Product rules are encoded in the jet definitions.
No differentiability, integration, or boundary trace results are assumed.
-/

abbrev Field3 := Fin 3 → ℂ
abbrev Deriv3 := Fin 3 → Field3
abbrev Real3 := Fin 3 → ℝ
abbrev Tensor3 := Fin 3 → Real3

/-- The real part of the Hermitian product of two scalar components. -/
def prodRe (z w : ℂ) : ℝ := (z * conj w).re

/-- Squared Euclidean magnitude of a complex vector. -/
def absSq (F : Field3) : ℝ :=
  ∑ j, Complex.normSq (F j)

/-- The derivative of the squared magnitude in direction `k`. -/
def dAbsSq (F : Field3) (D : Deriv3) (k : Fin 3) : ℝ :=
  2 * ∑ j, prodRe (D k j) (F j)

def kronecker (i j : Fin 3) : ℝ :=
  if i = j then 1 else 0

/-- Evaluate a function on the complementary cyclic pair of indices. -/
def cyclicPair {α : Type} (f : Fin 3 → Fin 3 → α) (i : Fin 3) : α :=
  if i = 0 then f 1 2 else if i = 1 then f 2 0 else f 0 1

def curl (D : Deriv3) : Field3 :=
  cyclicPair (fun j k => D j k - D k j)

def fieldDiv (D : Deriv3) : ℂ :=
  ∑ j, D j j

/-- Product-rule expansion of `div (a F)` with `g = ∇a`. -/
def weightedDiv (a : ℝ) (g : Real3) (F : Field3) (D : Deriv3) : ℂ :=
  (a : ℂ) * fieldDiv D + ∑ j, (g j : ℂ) * F j

/-- Componentwise real part of `conj F × G`. -/
def crossRe (F G : Field3) : Real3 :=
  cyclicPair (fun j k => prodRe (G k) (F j) - prodRe (G j) (F k))

/-- The six scalar curl equations and the two scalar divergence equations. -/
structure MaxwellAt (ε μ ω : ℝ) (g : Real3)
    (E H : Field3) (dE dH : Deriv3) : Prop where
  curlE : ∀ i, curl dE i = Complex.I * (ω : ℂ) * (μ : ℂ) * H i
  curlH : ∀ i, curl dH i = -(Complex.I * (ω : ℂ) * (ε : ℂ) * E i)
  divE : weightedDiv ε g E dE = 0
  divH : fieldDiv dH = 0

/-- One field's contribution to the time-averaged Maxwell stress. -/
def stressPart (a : ℝ) (F : Field3) (i j : Fin 3) : ℝ :=
  a * (2 * prodRe (F i) (F j) - kronecker i j * absSq F) / 4

def stress (ε μ : ℝ) (E H : Field3) (i j : Fin 3) : ℝ :=
  stressPart ε E i j + stressPart μ H i j

/-- Full product-rule expansion of `∂ₖ (stressPart a F)ᵢⱼ`. -/
def dStressPart (a : ℝ) (g : Real3) (F : Field3) (D : Deriv3)
    (k i j : Fin 3) : ℝ :=
  stressPart (g k) F i j +
    a * (2 * (prodRe (D k i) (F j) + prodRe (F i) (D k j)) -
      kronecker i j * dAbsSq F D k) / 4

/-- The permeability derivative vanishes in the magnetic contribution. -/
def dStress (ε μ : ℝ) (g : Real3) (E H : Field3) (dE dH : Deriv3)
    (k i j : Fin 3) : ℝ :=
  dStressPart ε g E dE k i j + dStressPart μ 0 H dH k i j

def tensorDiv (D : Fin 3 → Tensor3) (i : Fin 3) : ℝ :=
  ∑ j, D j i j

variable {ε μ ω : ℝ} {g : Real3} {E H : Field3} {dE dH : Deriv3}

/-- Tensor contraction with the multiplier Jacobian `J i j = ∂ⱼ Xᵢ`. -/
def contract (T J : Tensor3) : ℝ :=
  ∑ i, ∑ j, T i j * J i j

/-- Product-rule expansion of the divergence of the multiplier flux. -/
def fluxDiv (T : Tensor3) (D : Fin 3 → Tensor3)
    (X : Real3) (J : Tensor3) : ℝ :=
  ∑ i, ∑ j, (T i j * J i j + X i * D j i j)

/-- Jacobian of the radial multiplier `X = x - x₀`. -/
def radialJacobian : Tensor3 := kronecker

/-- Jacobian of the cylindrical multiplier `X = (x,y,0)`. -/
def cylindricalJacobian (i j : Fin 3) : ℝ :=
  if i = 2 then 0 else kronecker i j

end

end Cavity.Stress

end
section

namespace Cavity.Jump

open scoped ComplexConjugate
open MeasureTheory

noncomputable section

-- Coordinates in a real orthonormal frame adapted to the chosen normal.
-- `none` is the normal direction and `some a` indexes the tangent plane.
abbrev Axis := Option (Fin 2)
abbrev Tangent := Fin 2 → ℂ
abbrev FieldVec := Axis → ℂ
abbrev RealVec := Axis → ℝ

def frame (t : Tangent) (n : ℂ) : FieldVec
  | none => n
  | some a => t a

def tangent (F : FieldVec) (a : Fin 2) : ℂ := F (some a)

def normalVec (p : ℝ) : RealVec
  | none => p
  | some _ => 0

def tanSq (t : Tangent) : ℝ := ‖t 0‖ ^ 2 + ‖t 1‖ ^ 2

def fieldSq (F : FieldVec) : ℝ := ‖F none‖ ^ 2 + tanSq (tangent F)

def corr (z w : ℂ) : ℝ := (z * conj w).re

-- The time-averaged Maxwell stress with real material coefficients.
def stress (ε μ : ℝ) (E H : FieldVec) (i j : Axis) : ℝ :=
  (ε * (corr (E i) (E j) - (if i = j then fieldSq E / 2 else 0)) +
   μ * (corr (H i) (H j) - (if i = j then fieldSq H / 2 else 0))) / 2

-- Contraction with the normal selects the normal column of the tensor.
def traction (ε μ : ℝ) (E H : FieldVec) (i : Axis) : ℝ :=
  stress ε μ E H i none

-- A shared tangential electric trace and normal displacement determine
-- the electric field on each side of the dielectric interface.
def dielectric (ε : ℝ) (e : Tangent) (D : ℂ) : FieldVec :=
  frame e (D / (ε : ℂ))

-- Both traces use the same normal pointing out of the dielectric.
-- The magnetic trace and permeability are common to the two sides.
def jump (εi εo μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) : RealVec :=
  traction εi μ (dielectric εi e D) H -
  traction εo μ (dielectric εo e D) H

-- A unit complex Bloch factor preserves every stress component.
def phase (u : ℂ) (F : FieldVec) (i : Axis) : ℂ := u * F i

def flux (X t : RealVec) : ℝ :=
  X (some 0) * t (some 0) + X (some 1) * t (some 1) + X none * t none

-- These integral identities use a.e. equality of the displayed integrands.
-- Trace existence, the boundary conditions and integrability for applying
-- the divergence theorem must be established separately in the PDE setting.
variable {α : Type*} [MeasurableSpace α] (σ : Measure α)

end

end Cavity.Jump

end
section

/-! Integrated Maxwell multiplier calculation. The bulk and surface
coordinates are separate. At the wall and at the interface, the last
axis in each local orthonormal frame is the specified outward normal.
A zero measure describes an absent face or interface. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump

noncomputable section

structure VolumeData (X : Type*) [MeasurableSpace X] where
  vol : Measure X
  eps : X → ℝ
  mu : ℝ
  omega : ℝ
  g : X → Real3
  E : X → Field3
  H : X → Field3
  dE : X → Deriv3
  dH : X → Deriv3
  mult : X → Real3
  jac : X → Tensor3

structure WallData (W : Type*) [MeasurableSpace W] where
  surface : Measure W
  eps : W → ℝ
  mult : W → RealVec
  en : W → ℂ
  ht : W → Tangent

structure InterfaceData (I : Type*) [MeasurableSpace I] where
  surface : Measure I
  inside : I → ℝ
  outside : I → ℝ
  mult : I → RealVec
  et : I → Tangent
  dn : I → ℂ
  h : I → FieldVec

structure Ends (Y : Type*) [MeasurableSpace Y] where
  area : Measure Y
  eps : Y → ℝ
  mult : Y → RealVec
  E : Y → FieldVec
  H : Y → FieldVec
  u : Y → ℂ

variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]

variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)

def density (x : X) : ℝ :=
  contract (Stress.stress (v.eps x) v.mu (v.E x) (v.H x)) (v.jac x)

def grading (x : X) : ℝ := (∑ i, v.mult x i * v.g x i) * absSq (v.E x)

def divergence (x : X) : ℝ :=
  fluxDiv (Stress.stress (v.eps x) v.mu (v.E x) (v.H x))
    (dStress (v.eps x) v.mu (v.g x) (v.E x) (v.H x) (v.dE x) (v.dH x))
    (v.mult x) (v.jac x)

def metalFlux (μ : ℝ) : ℝ :=
  ∫ x, flux (wall.mult x)
    (traction (wall.eps x) μ (frame 0 (wall.en x)) (frame (wall.ht x) 0)) ∂wall.surface

def layerFlux (μ : ℝ) : ℝ :=
  ∫ x, flux (layer.mult x)
    (jump (layer.inside x) (layer.outside x) μ (layer.et x) (layer.dn x) (layer.h x))
    ∂layer.surface

def endFlux (μ : ℝ) : ℝ :=
  (∫ x, flux (ends.mult x) (traction (ends.eps x) μ
    (phase (ends.u x) (ends.E x)) (phase (ends.u x) (ends.H x))) ∂ends.area) -
  (∫ x, flux (ends.mult x) (traction (ends.eps x) μ (ends.E x) (ends.H x)) ∂ends.area)

def surfaceStress (μ : ℝ) : ℝ :=
  ∫ x, wall.mult x none * (μ * tanSq (wall.ht x) - wall.eps x * ‖wall.en x‖ ^ 2)
    ∂wall.surface

def interfaceStress : ℝ :=
  ∫ x, layer.mult x none * (layer.inside x - layer.outside x) *
    (tanSq (layer.et x) + ‖layer.dn x‖ ^ 2 / (layer.inside x * layer.outside x))
    ∂layer.surface

def metalIntegrable (μ : ℝ) : Prop :=
  Integrable (fun x => flux (wall.mult x)
    (traction (wall.eps x) μ (frame 0 (wall.en x)) (frame (wall.ht x) 0))) wall.surface

def layerIntegrable (μ : ℝ) : Prop :=
  Integrable (fun x => flux (layer.mult x)
    (jump (layer.inside x) (layer.outside x) μ (layer.et x) (layer.dn x) (layer.h x))) layer.surface

def endIntegrable (μ : ℝ) : Prop :=
  Integrable (fun x => flux (ends.mult x)
    (traction (ends.eps x) μ (ends.E x) (ends.H x))) ends.area

def energyIntegrable : Prop :=
  Integrable (fun x => v.eps x * absSq (v.E x) + v.mu * absSq (v.H x)) v.vol

/-- Analytic inputs. Gauss–Green acts on the unsimplified tensor flux.
In particular it assumes neither the material jump law nor a vanishing
end contribution. Maxwell equations hold away from the interface. -/
structure Regular : Prop where
  equations : ∀ᵐ x ∂v.vol, MaxwellAt (v.eps x) v.mu v.omega (v.g x)
    (v.E x) (v.H x) (v.dE x) (v.dH x)
  phase_unit : ∀ᵐ x ∂ends.area, ‖ends.u x‖ = 1
  inner_pos : ∀ᵐ x ∂layer.surface, 0 < layer.inside x
  outer_pos : ∀ᵐ x ∂layer.surface, 0 < layer.outside x
  tensor_int : Integrable (density v) v.vol
  grad_int : Integrable (grading v) v.vol
  energy_int : energyIntegrable v
  metal_int : metalIntegrable wall v.mu
  layer_int : layerIntegrable layer v.mu
  end_int : endIntegrable ends v.mu
  gauss : metalFlux wall v.mu + layerFlux layer v.mu + endFlux ends v.mu =
    ∫ x, divergence v x ∂v.vol

def stored : ℝ :=
  (∫ x, v.eps x * absSq (v.E x) + v.mu * absSq (v.H x) ∂v.vol) / 4

def longitudinal : ℝ :=
  ∫ x, v.eps x * Complex.normSq (v.E x 2) + v.mu * Complex.normSq (v.H x 2) ∂v.vol

end
end Cavity.Rellich

end
section

namespace Cavity.Graded

open Filter Topology

/-- Scalar data of the radial identity. The integral estimates and the identity
itself are inputs from the Maxwell theory. No positivity of M is assumed here. -/
structure Radial (η k hmin hmax : ℝ) where
  U : ℝ
  M : ℝ
  Mh : ℝ
  Eh : ℝ
  J : ℝ
  grad : ℝ
  G : ℝ
  eta_pos : 0 < η
  k_pos : 0 < k
  U_pos : 0 < U
  hmin_nonneg : 0 ≤ hmin
  hmax_pos : 0 < hmax
  lower : hmin * M ≤ Mh
  upper : Mh ≤ hmax * M
  electric : 0 ≤ Eh
  radial : Mh - Eh + J - grad = 4 * U
  factor : G = 2 * η * k * U / M

variable {η k hmin hmax : ℝ}

namespace Radial

variable (s : Radial η k hmin hmax)

noncomputable def D : ℝ := s.Mh / (4 * s.U)

end Radial

/-- A is the nonnegative interface integral after removing the permittivity
jump. Its vanishing criterion in terms of field traces is an analytic input. -/
structure Layers (s : Radial η k hmin hmax) where
  ein : ℝ
  eout : ℝ
  A : ℝ
  ein_pos : 0 < ein
  eout_pos : 0 < eout
  nonneg : 0 ≤ A
  flat : s.grad = 0
  jump : s.J = (ein - eout) * A

namespace Layers

variable {s : Radial η k hmin hmax} (L : Layers s)

end Layers

section Spectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The eigenspace input identifies the projected dissipation form on each
unit vector with the loss functional of its corresponding PEC eigenfield.
The operator can in particular be the linear map of the dissipation matrix. -/
def LinerModes (η k hmin hmax Rs tanδ : ℝ) (p : V → ℝ) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ x : V, ‖x‖ = 1 → ∃ (s : Radial η k hmin hmax) (L : Layers s),
    L.ein < L.eout ∧ 0 ≤ p x ∧
    inner ℂ x (T x) = ((p x * tanδ + Rs / s.G : ℝ) : ℂ)

variable {Rs tanδ : ℝ} {p : V → ℝ} {T : V →ₗ[ℂ] V}

end Spectrum

end Cavity.Graded

end
section

/-! A single entire series for the modified and the ordinary Bessel pairs.
For index m its derivative is the series with index m+1. -/
namespace Cavity.Series
open Set Filter
open scoped Topology
noncomputable section

def term (m n : ℕ) (t : ℝ) :=
  t ^ n / ((n.factorial : ℝ) * ((n+m).factorial : ℝ))

def family (m : ℕ) (t : ℝ) := ∑' n, term m n t

def first (sign x : ℝ) := family 0 (sign * x^2 / 4)
def second (sign x : ℝ) := x / 2 * family 1 (sign * x^2 / 4)

def radial (x : ℝ) := first 1 x ^ 2 - second 1 x ^ 2
def transverse (x : ℝ) := 2 / x * first 1 x * second 1 x - radial x
def eFactor (ka x : ℝ) := if x = 0 then 1 + ka ^ 2 / 8 else
  radial x + (1 + (ka/x)^2) * transverse x
def hFactor (ka x : ℝ) := if x = 0 then ka ^ 2 / 8 else (ka/x)^2 * transverse x

end
end Cavity.Series

end
section

/-! The synchronous dipole in cylindrical coordinates. The axial factor is
removed, H includes the vacuum impedance, and K is the imaginary axial
wavenumber. The factors of er, ep, ez are cos, sin, cos, respectively.
The factors of hr, hp, hz are sin, cos, sin. -/

namespace Cavity.Classification
open Set

/-- The six curl and two divergence equations away from the axis.
The transverse components extend continuously to the axis in the
chosen polarization. No polynomial form is required. -/
structure System (a : ℝ) (K : ℂ) where
  er : ℝ → ℂ
  ep : ℝ → ℂ
  ez : ℝ → ℂ
  hr : ℝ → ℂ
  hp : ℝ → ℂ
  hz : ℝ → ℂ
  cer : ContinuousOn er (Icc 0 a)
  cep : ContinuousOn ep (Icc 0 a)
  cez : ContinuousOn ez (Icc 0 a)
  chp : ContinuousOn hp (Icc 0 a)
  chz : ContinuousOn hz (Icc 0 a)
  axis : ep 0 = -er 0
  faraday_r : ∀ r ∈ Ioo 0 a, -ez r / (r:ℂ) - K * ep r = K * hr r
  ampere_r : ∀ r ∈ Ioo 0 a, hz r / (r:ℂ) - K * hp r = -K * er r
  faraday_p : ∀ r ∈ Ioo 0 a, HasDerivAt ez (K * (er r - hp r)) r
  ampere_p : ∀ r ∈ Ioo 0 a, HasDerivAt hz (K * (ep r + hr r)) r
  faraday_z : ∀ r ∈ Ioo 0 a, HasDerivAt ep (K * hz r - (ep r + er r) / (r:ℂ)) r
  ampere_z : ∀ r ∈ Ioo 0 a, HasDerivAt hp (-K * ez r - (hp r - hr r) / (r:ℂ)) r
  div_e : ∀ r ∈ Ioo 0 a, HasDerivAt er (-K * ez r - (er r + ep r) / (r:ℂ)) r
  div_h : ∀ r ∈ Ioo 0 a, HasDerivAt hr (-K * hz r - (hr r - hp r) / (r:ℂ)) r

namespace System
variable {a : ℝ} {K : ℂ} (s : System a K)

end System
end Cavity.Classification

end
section

/-! Fourier analysis in normalized angle and axial position. A half-open
period gives a measurable choice of coordinates. The phase twist need
not be a continuous function on the quotient. -/

open MeasureTheory UnitAddTorus
namespace Cavity.Torus
noncomputable section

abbrev Plane := UnitAddTorus (Fin 2)

abbrev average : Measure Plane :=
  Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle)

def coordinate (x : Plane) (i : Fin 2) : ℝ :=
  (AddCircle.equivIoc 1 (-(1:ℝ)/2) (x i)).val

def angle (x : Plane) := 2 * Real.pi * coordinate x 0

def height (L : ℝ) (x : Plane) := L * coordinate x 1

def twist (ψ : ℝ) (x : Plane) :=
  Complex.exp (-Complex.I * (ψ * coordinate x 1 : ℝ))

def coeff (ψ : ℝ) (i : Index) (f : Plane → ℂ) :=
  mFourierCoeff (fun x => twist ψ x * f x) ((finTwoArrowEquiv ℤ).symm i)

variable {R : Type*} [MeasurableSpace R] (ρ : Measure R)

def density (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (i : Index) (r : R) : ℝ :=
  ∑ j : Fin 3, ‖coeff ψ i (f r j)‖ ^ 2

def modes (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (i : Index) : ℝ :=
  ∫ r, density ψ f i r ∂ρ

def energy (f : R → Fin 3 → Plane → ℂ) : ℝ :=
  ∫ p, ∑ j : Fin 3, ‖f p.1 j p.2‖ ^ 2 ∂(ρ.prod average)

def finite (f : R → Fin 3 → Plane → ℂ) : Prop :=
  ∀ j, MemLp (fun p : R × Plane => f p.1 j p.2) 2 (ρ.prod average)

end
end Cavity.Torus

end
section

/-! The radial measure includes the Jacobian, angular and axial volumes,
permittivity and time averaging. Both fields use the same measure when
the magnetic field is scaled by the vacuum impedance. -/
open MeasureTheory Set
namespace Cavity.Cylinder
open Torus Classification
noncomputable section

abbrev radial (ε L a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 a)).withDensity (fun r => ENNReal.ofReal (ε * Real.pi * L / 2 * r))

abbrev Field := ℝ → Fin 3 → Plane → ℂ

def cosine (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) (j : Fin 3) :=
  coeff ψ (1,n) (f r j) + coeff ψ (-1,n) (f r j)

def sine (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) (j : Fin 3) :=
  Complex.I * (coeff ψ (1,n) (f r j) - coeff ψ (-1,n) (f r j))

def polarized (ψ : ℝ) (n : ℤ) (f : Field) (mag : Bool) (r : ℝ) :=
  if mag then ‖sine ψ n f r 0‖ ^ 2 + ‖cosine ψ n f r 1‖ ^ 2 + ‖sine ψ n f r 2‖ ^ 2
  else ‖cosine ψ n f r 0‖ ^ 2 + ‖sine ψ n f r 1‖ ^ 2 + ‖cosine ψ n f r 2‖ ^ 2

/-- The selected coefficients satisfy the regular synchronous cylindrical
system. This identifies six functions, without an energy comparison. -/
def Represents {a k : ℝ} (ψ : ℝ) (n : ℤ) (e h : Field)
    (p : System a (Complex.I * k)) : Prop :=
  ∀ r ∈ Ioo 0 a,
    cosine ψ n e r 0 = p.er r ∧ sine ψ n e r 1 = p.ep r ∧ cosine ψ n e r 2 = p.ez r ∧
    sine ψ n h r 0 = p.hr r ∧ cosine ψ n h r 1 = p.hp r ∧ sine ψ n h r 2 = p.hz r

/-- After factoring out the global phase, the two fields have opposite
conjugation signs. The only remaining spectral phase is 0 or π. -/
def Standing (ρ : Measure ℝ) (ψ : ℝ) (e h : Field) : Prop :=
  ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
    ∃ b : ℂ, ‖b‖ = 1 ∧
      (∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, e r j x = b * star (e r j x)) ∧
      (∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, h r j x = -b * star (h r j x))

end
end Cavity.Cylinder

end
section

/-! Both radial branches of the pipe weight are obtained by evaluating
one real analytic series at t = (z²-k²)a²/4. We bound the reciprocal
directly, without using Bessel asymptotics at infinity. -/

namespace Cavity.PipeWeight
open Series Set Real MeasureTheory
noncomputable section

def long (t : ℝ) := family 0 t ^ 2 - t * family 1 t ^ 2
def trans (t : ℝ) := family 1 t ^ 2 - family 0 t * family 2 t
def arg (a k z : ℝ) := (z^2 - k^2)*a^2/4
def energy (a k z : ℝ) :=
  long (arg a k z) + (z*a/2)^2 * trans (arg a k z)
def weight (a k z : ℝ) :=
  π * a^2 * energy a k z / family 0 (arg a k z) ^ 2

end
end Cavity.PipeWeight

end
section

/-! Normalized monopole solution and its two radial moments.
The signed separation parameter d is the difference of squared
longitudinal and vacuum wavenumbers. -/
namespace Cavity.Radial
open Series Set PipeWeight
noncomputable section

def t (d r : ℝ) := d * r^2 / 4
def u (d r : ℝ) := family 0 (t d r)
def v (d r : ℝ) := r / 2 * family 1 (t d r)

end
end Cavity.Radial

end
section

/-! Axisymmetric vacuum Maxwell equations with the common axial phase
removed. The other polarization follows on replacing E by ηH and ηH
by -E. No division by the transverse wavenumber is needed. -/
namespace Cavity.Monopole
open Radial Set
noncomputable section

/-- The two polarizations each obey this system. The last equation
is the axial curl equation multiplied by the radius. -/
structure Sector (a k z : ℝ) where
  ez : ℝ → ℂ
  er : ℝ → ℂ
  hp : ℝ → ℂ
  ce : ContinuousOn ez (Ico 0 a)
  ch : ContinuousOn hp (Ico 0 a)
  ampere_r : ∀ r ∈ Ioo 0 a, -(Complex.I * z) * hp r = -(Complex.I * k) * er r
  faraday_p : ∀ r ∈ Ioo 0 a, HasDerivAt ez
    (Complex.I * z * er r - Complex.I * k * hp r) r
  ampere_z : ∀ r ∈ Ioo 0 a, HasDerivAt (fun x : ℝ => (x:ℂ) * hp x)
    (-(Complex.I * k) * (r:ℂ) * ez r) r

namespace Sector
variable {a k z : ℝ} (s : Sector a k z)

def magnetic (x : ℝ) := s.hp x / (-(Complex.I * k))

end Sector

open Torus MeasureTheory

/-- The third component is axial. The electric azimuthal component is
the negative magnetic component in the dual sector, in normalized units. -/
def Projects {a k z : ℝ} (ψ : ℝ) (n : ℤ) (e : Cylinder.Field)
    (tm te : Sector a k z) : Prop :=
  ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 0) = tm.er r ∧
    coeff ψ (0,n) (e r 1) = -te.hp r ∧ coeff ψ (0,n) (e r 2) = tm.ez r

end
end Cavity.Monopole

end
section

namespace Cavity

/-- Weight in the linac impedance formula. -/
def wave (standing : Bool) : ℝ := if standing then 1 else 2

/-- The extra copy in a real mode must be a distinct mode. -/
def HasPartner (p : Spectrum) (i : Index) : Prop :=
  ∃ j, i ≠ j ∧ p.mode j = p.mode i

/-- Normalizations for one synchronous harmonic of the electric field.
The voltage is complex. The last equality splits off the orthogonal TE part. -/
structure Acceleration (m : Cell) where
  harmonic : ℤ
  standing : Bool
  paired : standing = true → HasPartner m.electric (0,harmonic)
  length : ℝ
  radius : ℝ
  k : ℝ
  eps : ℝ
  eta : ℝ
  length_pos : 0 < length
  radius_pos : 0 < radius
  k_pos : 0 < k
  eps_pos : 0 < eps
  eta_pos : 0 < eta
  vacuum : eps * eta * m.omega = k
  energy_pos : 0 < m.energy
  amplitude : ℂ
  phiE : ℝ
  phiE_pos : 0 < phiE
  te : ℝ
  te_nonneg : 0 ≤ te
  monopole : m.electric.mode (0,harmonic) =
    eps * Real.pi * radius ^ 2 * length / 4 * ‖amplitude‖ ^ 2 * phiE + te

namespace Acceleration

variable {m : Cell} (a : Acceleration m)

noncomputable def voltage : ℂ := a.length * a.amplitude
noncomputable def impedance : ℝ := ‖a.voltage‖ ^ 2 / (m.omega * m.energy)
noncomputable def ceiling (standing : Bool) : ℝ :=
  wave standing * (a.eta * (a.k * a.length)) / (Real.pi * (a.k * a.radius) ^ 2 * a.phiE)

end Acceleration
end Cavity

end
section

/-! Constant real symmetric permittivity. The displacement D replaces
εE in the electric stress. The electric term alone jumps because H has
the same trace on both sides and permeability is constant. -/
namespace Cavity.Anisotropic
open Stress
noncomputable section

def applyTensor (A : Tensor3) (E : Field3) (i : Fin 3) :=
  ∑ j, (A i j : ℂ) * E j

def pairing (E D : Field3) : ℝ := ∑ i, prodRe (E i) (D i)

def dElectric (E D : Field3) (dE dD : Deriv3) (k i j : Fin 3) :=
  (2 * (prodRe (dE k i) (D j) + prodRe (E i) (dD k j)) -
    kronecker i j * (pairing (dE k) D + pairing E (dD k))) / 4

open Jump

def work (E D : FieldVec) :=
  corr (E none) (D none) + corr (E (some 0)) (D (some 0)) + corr (E (some 1)) (D (some 1))

def electricTraction (E D : FieldVec) (i : Axis) :=
  (2 * corr (E i) (D none) - (if i = none then work E D else 0)) / 4

end
end Cavity.Anisotropic

end
section

/-! The longitudinal electric component alone supplies the harmonic
budget for the cylindrical wall product and peak estimates. -/
namespace Cavity.Axial
open MeasureTheory Torus Set
noncomputable section

def onlyZ (f : Cylinder.Field) : Cylinder.Field := fun r j x =>
  if j = 2 then f r 2 x else 0

end
end Cavity.Axial

end
section

namespace Cavity.Axion

open scoped RealInnerProductSpace

/-!
Part A of Theorem 4 in real Hilbert spaces.

`E` is the positive electric subspace itself. Membership of the constant
axial field `z` in this subspace is the analytic input obtained by Green's
formula against the electric kernel. The basis is indexed starting at zero.

`F` is the magnetic field space. The weak Maxwell solution `u` and its
curl `w` enter through the coefficient equation and the Green pairing.
Neither spectral sum is assumed.
-/

structure Spectrum (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  e : HilbertBasis ℕ ℝ E
  z : E
  u : E
  w : F
  ω : ℕ → ℝ
  c : ℝ
  V : ℝ
  c_pos : 0 < c
  V_pos : 0 < V
  ω_pos : ∀ n, 0 < ω n
  volume : ‖z‖ ^ 2 = V
  coeff : ∀ n, ⟪e n, u⟫ = ⟪e n, z⟫ / (ω n / c) ^ 2
  green : ⟪z, u⟫ = ‖w‖ ^ 2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared energies of the affine trial space `w + K`. The application
identifies `K` with the curl kernel and takes `curl w = z` as PDE input. -/
def trialEnergies (w : F) (K : Submodule ℝ F) : Set ℝ :=
  {a | ∃ k ∈ K, a = ‖w + k‖ ^ 2}

/-- The analytic Hodge decomposition of the centroidal trial field.
`K` is the curl kernel, `M` is the magnetic harmonic subspace, and `grad`
is the gradient of the Neumann warping solution. The norm of `H₀` is
the geometric input from the definition of the centroidal inertia. -/
structure HodgeData (w : F) where
  K : Submodule ℝ F
  M : Submodule ℝ F
  H₀ : F
  grad : F
  harm : F
  Izz : ℝ
  Izz_pos : 0 < Izz
  inertia : ‖H₀‖ ^ 2 = Izz / 4
  decomp : H₀ = w + grad + harm
  M_le_K : M ≤ K
  grad_mem : grad ∈ K
  harm_mem : harm ∈ M
  w_perp : ∀ k ∈ K, ⟪w, k⟫ = 0
  grad_perp : ∀ m ∈ M, ⟪grad, m⟫ = 0

namespace HodgeData

variable {w : F} (d : HodgeData w)

end HodgeData

namespace Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable (s : Spectrum E F)

/-- In the real model the squared coefficient is the squared absolute value. -/
noncomputable def formFactor (n : ℕ) : ℝ :=
  ⟪s.e n, s.z⟫ ^ 2 / s.V

noncomputable def moment : ℝ :=
  ∑' n : ℕ, s.formFactor n / s.ω n ^ 2

variable (d : HodgeData s.w)

end Spectrum

end Cavity.Axion

end
section

namespace Cavity.Bessel

open Set Filter
open scoped Topology

/-- The regular modified Bessel pair. The derivative at zero is stated
separately because the quotient in the second identity is singular there. -/
structure Pair where
  I₀ : ℝ → ℝ
  I₁ : ℝ → ℝ
  zero₀ : I₀ 0 = 1
  zero₁ : I₁ 0 = 0
  d₀ : ∀ x : ℝ, HasDerivAt I₀ (I₁ x) x
  d₁ : ∀ x : ℝ, x ≠ 0 → HasDerivAt I₁ (I₀ x - I₁ x / x) x
  d₁_zero : HasDerivAt I₁ (1 / 2) 0

namespace Pair

variable (p : Pair)

/-- The first normalized radial factor. -/
noncomputable def A (x : ℝ) : ℝ :=
  p.I₀ x ^ 2 - p.I₁ x ^ 2

/-- The second normalized radial factor, used only for nonzero arguments. -/
noncomputable def B (x : ℝ) : ℝ :=
  p.I₁ x ^ 2 - p.I₀ x ^ 2 + 2 / x * p.I₀ x * p.I₁ x

/-- At fixed `ka`, the positive branch uses `γ² = 1 + (ka/x)²`. -/
noncomputable def phiE (ka x : ℝ) : ℝ :=
  if x = 0 then 1 + ka ^ 2 / 8 else p.A x + (1 + (ka / x) ^ 2) * p.B x

noncomputable def phiH (ka x : ℝ) : ℝ :=
  if x = 0 then ka ^ 2 / 8 else (ka / x) ^ 2 * p.B x

/-- The local Taylor input is supplied in factored form. Only continuity
of the two coefficients at zero and their indicated values are needed.
The Bessel series establishing these data are not assumed elsewhere. -/
structure Taylor (p : Pair) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  cu : ContinuousAt u 0
  cv : ContinuousAt v 0
  u0 : u 0 = 1 / 4
  v0 : v 0 = 1 / 16
  series₀ : ∀ᶠ x in 𝓝 (0 : ℝ), p.I₀ x = 1 + x ^ 2 * u x
  series₁ : ∀ᶠ x in 𝓝 (0 : ℝ), p.I₁ x = x * (1 / 2 + x ^ 2 * v x)

end Pair

end Cavity.Bessel

end
section

/-! A radial cutoff and the two support calculations behind the
extension of the pipe difference. A cell test restricted to the pipe
can be cut off inside its wall. Both the test and its curl are
unchanged in a neighborhood of the larger beam. -/
namespace Cavity.Collar
open PipeEnergy MeasureTheory Set Filter Real Inductance
open scoped RealInnerProductSpace Topology
noncomputable section

def cutoff (b a r : ℝ) :=
  max 0 (min 1 ((a - (a-b)/4 - r) / ((a-b)/2)))

def current (dip : Bool) (b r θ : ℝ) : ℝ :=
  if r ≤ b then (if dip then 4 * r * cos θ / (π*b^4) else 1 / (π*b^2)) else 0

def potential (dip : Bool) (μ b a r θ : ℝ) : ℝ :=
  if dip then dipoleZ μ b a r θ else monopole μ b a r

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
  {V W H K P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

end
end Cavity.Collar

end
section

/-! An elementary spherical TE example. In units with core radius one,
take wavenumbers 2π and π in the two layers. The impedance improvement
uses the radial identity, independently of a numerical root finder. -/

open Real Set Filter
open scoped Topology
namespace Cavity.CoreSphere
noncomputable section

/-- The regular Riccati–Bessel function of order one, scaled in radius. -/
def profile (k r : ℝ) := sinc (k*r) - cos (k*r)

def slope (k r : ℝ) :=
  cos (k*r) / r - sin (k*r) / (k*r^2) + k * sin (k*r)

end
end Cavity.CoreSphere

end
section

noncomputable section
namespace Cavity.Dipole

open Filter intervalIntegral
open scoped Real Topology ComplexConjugate

def phase (E s : ℂ) : ℝ := (conj E * s).re

def poly (x c : ℝ) : ℝ := x ^ 4 + 12 * x ^ 2 + c

def boreScale (ε L a : ℝ) : ℝ := ε * π * a ^ 2 * L / 4

-- The angular integral from the six field components, with H scaled by η.
-- Each squared sine or cosine contributes π. The sign of the second
-- transverse amplitude is immaterial to its squared norm.
def angular (k r : ℝ) (w E : ℂ) : ℝ :=
  let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * E
  π * (‖w + d‖ ^ 2 + ‖w - d‖ ^ 2 + k ^ 2 * r ^ 2 * ‖E‖ ^ 2)

def bore (ε L k a : ℝ) (w E : ℂ) : ℝ :=
  ε * L / 4 * ∫ r in (0 : ℝ)..a, angular k r w E * r

variable {u v E s V : ℂ}

def cusp (x : ℝ) (E s : ℂ) : ℝ :=
  poly x 12 / 48 * ‖E‖ ^ 2 + |phase E s| / 2 + ‖s‖ ^ 2 / 4

-- The projected energy inequalities are the analytic inputs from
-- equipartition and projection. The vacuum relation is ω ε₀ = k / η₀.
structure Inputs (ε L k a η ω σ U : ℝ) (u v E s V : ℂ) : Prop where
  hε : 0 < ε
  hL : 0 < L
  hk : 0 < k
  ha : 0 < a
  hη : 0 < η
  hω : 0 < ω
  hσ : 0 < σ
  hU : 0 < U
  kick : E = u - v
  hybrid : s = u + v
  vacuum : ω * ε = k / η
  voltage : V = (L : ℂ) * E
  electric : 4 / σ * bore ε L k a u E ≤ U
  magnetic : 4 / σ * bore ε L k a v E ≤ U

variable {ε L k a η ω σ U : ℝ}

def bracket (x L : ℝ) (E s V : ℂ) : ℝ :=
  poly x 12 / 48 * ‖V‖ ^ 2 + L ^ 2 / 2 * |phase E s| + L ^ 2 / 4 * ‖s‖ ^ 2

-- The arguments t and x stand for kL and ka respectively.
def ceiling (σ η t x c : ℝ) : ℝ :=
  σ * (48 * η * t) / (π * x ^ 2 * poly x c)

end Cavity.Dipole

end
end
section

/-! Finite trapped mode. The frequency coordinate y is translated by k₀,
so the two functions F(y) and W(y) refer to k_z = y + k₀. Both Fourier
pairings below clear the common factor 2π in the measure. -/
open Real Set MeasureTheory
namespace Cavity.FinitePipe
noncomputable section

def window (L δ y : ℝ) :=
  (L + δ) * sinc ((L + δ) * y / 2) * sinc (δ * y / 2)

/-- The linear reciprocal bound follows for any positive continuous weight
with W(y) ∼ c/|y|, c > 0, and also covers faster growing weights. -/
structure Weight (W : ℝ → ℝ) where
  pos : ∀ y, 0 < W y
  cont : Continuous W
  C : ℝ
  Cpos : 0 < C
  growth : ∀ y, 1 / W y ≤ C * (1 + |y|)

variable {W : ℝ → ℝ} (w : Weight W)

def cost (L ω ε I₀ : ℝ) (W : ℝ → ℝ) (δ : ℝ) :=
  2 / (ω * ε * I₀ ^ 2) * ((∫ y, window L δ y ^ 2 / W y) / (2 * π))

end
end Cavity.FinitePipe

end
section

/-! The Fourier coefficient in a transverse component of the cylindrical
frame. The measure on the angular and axial cell contains the averaging
factor. The radial measure contains the Jacobian, material and energy scale. -/

open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.Floquet
noncomputable section

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
  (μ : Measure X) (ρ : Measure R) (angle z : X → ℝ)

def phase (period : ℝ) (anti : Bool) (i : Index) (x : X) :=
  (i.1 : ℝ) * angle x +
    axial (if anti then Real.pi else 0) period i * z x

def kernel (period : ℝ) (anti : Bool) (i : Index) (x : X) : ℂ :=
  Complex.exp (-Complex.I * phase angle z period anti i x)

def coefficient (period : ℝ) (anti : Bool) (i : Index) (f : X → ℂ) : ℂ :=
  ∫ x, f x * kernel angle z period anti i x ∂μ

def harmonic (period : ℝ) (anti : Bool) (f : R → Fin 3 → X → ℂ) (i : Index) : ℝ :=
  ∫ r, ∑ j : Fin 3, ‖coefficient μ angle z period anti i (f r j)‖ ^ 2 ∂ρ

end
end Cavity.Floquet

end
section

/-! High-frequency behavior of the pipe trace weight. The identity
relating the two radial moments bounds the Bessel ratio directly. -/
namespace Cavity.PipeWeight
open Series Real Filter
open scoped Topology

end Cavity.PipeWeight

end
section

open Filter Real Set
open scoped Topology RealInnerProductSpace

namespace Cavity.HOM
noncomputable section

/-- The two trial-space inclusions may have different curl ranges.
For both currents use the same normalization throughout the family. -/
structure Family (a μ : ℝ) (V H W K Z T : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] where
  a_pos : 0 < a
  mu_pos : 0 < μ
  C : V →ₗ[ℝ] H
  D : W →ₗ[ℝ] K
  F : Z →ₗ[ℝ] T
  intoCell : Inductance.CurlExtension C D
  intoLarge : Inductance.CurlExtension D F
  j : ℝ → V
  J : ℝ → W
  largeJ : ℝ → Z
  small : ℝ → V
  cell : ℝ → W
  large : ℝ → Z
  weakSmall : ∀ b ∈ Ioo 0 a, Inductance.IsWeakSolution μ C (j b) (small b)
  weakCell : ∀ b ∈ Ioo 0 a, Inductance.IsWeakSolution μ D (J b) (cell b)
  weakLarge : ∀ b ∈ Ioo 0 a, Inductance.IsWeakSolution μ F (largeJ b) (large b)
  support : ∀ b ∈ Ioo 0 a, intoCell.PreservesPairing (j b) (J b)
  outer : ∀ b ∈ Ioo 0 a, intoLarge.PreservesPairing (J b) (largeJ b)
  cutoff : ∀ b ∈ Ioo 0 a, ∀ r ∈ Ioo 0 a, b < r →
    ∃ P : W →ₗ[ℝ] V, intoCell.Localized P (small b - small r) (J b - J r)

namespace Family
variable {a μ : ℝ} {V H W K Z T : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (p : Family a μ V H W K Z T)

def excess (b : ℝ) := ⟪p.J b,p.cell b⟫ - ⟪p.j b,p.small b⟫

end Family
end
end Cavity.HOM

end
section

/-! The contribution of one transverse magnetic frequency in the open
pipe. Below cutoff, a radial limit determines the on-axis amplitude
without assuming the Bessel formula for the trace. -/

namespace Cavity.Infinite
open Monopole Radial Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

variable {a k z j : ℝ}

def sectionEnergy (s : Sector a k z) :=
  2 * π * ∫ r in (0:ℝ)..a, r * (‖s.ez r‖^2 + ‖s.er r‖^2)

end
end Cavity.Infinite

end
section

namespace Cavity.Jacket

open Filter Set MeasureTheory Asymptotics
open scoped Topology

noncomputable def lambda0 (f k h : ℝ) : ℝ := f / (k * h)

noncomputable def mu (lam : ℝ → ℝ) (δ : ℝ) : ℝ := lam δ / δ

/-- A selected exact PEC root for each sufficiently small positive thickness.
No differentiability or uniqueness of the selected branch is asserted. -/
structure Tuning (F : ℝ → ℝ → ℝ) (l u x₀ D : ℝ) (lam : ℝ → ℝ) : Prop where
  at_zero : lam 0 = x₀
  initial_root : F (lam 0) 0 = 0
  exact_pec : ∀ᶠ δ : ℝ in 𝓝[>] 0, lam δ ∈ Icc l u ∧ F (lam δ) δ = 0
  positive : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    0 < lam δ ∧ 0 < mu lam δ ∧ mu lam δ * δ = lam δ
  error : ∀ᶠ δ : ℝ in 𝓝[>] 0, |lam δ - x₀| ≤ D * δ
  rate : (fun δ => lam δ - x₀) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ)
  limit : Tendsto lam (𝓝[>] 0) (𝓝 x₀)
  high_permeability : Tendsto (mu lam) (𝓝[>] 0) atTop

variable {V : Type*} [NormedAddCommGroup V]

/-- Radial electric energy on the selected branch. The constant weight
includes permittivity, angular and axial integration, and normalization. -/
noncomputable def exteriorEnergy (w a : ℝ) (E : ℝ → ℝ → V) (δ : ℝ) : ℝ :=
  ∫ r in a..a + δ, w * r * ‖E δ r‖ ^ 2

/-- The field is uniformly bounded on the shrinking annuli. Integrability
is explicit so that the integral represents the actual electric energy. -/
def BoundedJacket (w a M : ℝ) (E : ℝ → ℝ → V) : Prop :=
  ∀ᶠ δ : ℝ in 𝓝[>] 0,
    IntervalIntegrable (fun r => w * r * ‖E δ r‖ ^ 2) volume a (a + δ) ∧
    ∀ r ∈ Icc a (a + δ), ‖E δ r‖ ≤ M

/-- Equipartition gives total energy twice the sum of the electric energies. -/
noncomputable def rq (voltage ω B X : ℝ) : ℝ :=
  voltage ^ 2 / (ω * (2 * (B + X)))

noncomputable def rqCeiling (σ η k L a Φ : ℝ) : ℝ :=
  σ * η * (k * L) / (Real.pi * (k * a) ^ 2 * Φ)

end Cavity.Jacket

end
section

/-! Match the axial amplitude one in the vacuum bore. The magnetic
component h contains the impedance factor and the factor i. The electric
components in the shell have magnitudes |f| and |h/β|. -/
namespace Cavity.Jacket
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

def magnitude (a β : ℝ) (f h : ℝ → ℝ → ℝ) (δ r : ℝ) :=
  √(f δ ((r-a)/δ) ^ 2 + (h δ ((r-a)/δ) / β) ^ 2)

def boreEnergy (ε L a Φ σ : ℝ) := ε * π * a^2 * L * Φ / (2*σ)

def shellEnergy (ε L a β σ : ℝ) (f h : ℝ → ℝ → ℝ) :=
  exteriorEnergy (ε * π * L / σ) a (magnitude a β f h)

end
end Cavity.Jacket

end
section

open Filter Real
open scoped Topology
namespace Cavity
noncomputable section

def argument (ka β : ℝ) := ka * √(1 - β ^ 2) / β

end
end Cavity

end
section

/-! Projected loss on an energy-normalized eigenspace. D maps modal
coefficients to dielectric fields in the weighted electric norm and H
to magnetic wall traces in the unweighted surface norm. -/
namespace Cavity.Loss
open Graded
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {V E F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : V →L[ℂ] E) (H : V →L[ℂ] F)

def matrix (U ω Rs t : ℝ) : V →L[ℂ] V :=
  ((t / (2*U) : ℝ) : ℂ) • (D.adjoint.comp D) +
    ((Rs / (2*ω*U) : ℝ) : ℂ) • (H.adjoint.comp H)

def participation (U : ℝ) (x : V) : ℝ := ‖D x‖^2 / (2*U)

variable {U ω μ η k lo hi Rs t : ℝ}

/-- Uniform liner geometry over the unit sphere of the eigenspace.
Only the energy and trace norm are identified with the scalar moments. -/
def Geometry (H : V →L[ℂ] F) (U μ η k lo hi : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → ∃ (s : Radial η k lo hi) (L : Layers s),
    L.ein < L.eout ∧ s.U = U ∧ s.M = μ * ‖H x‖^2

end
end Cavity.Loss

end
section

/-! Pass from the unsimplified Green formula and pointwise support
bounds to estimates on measured surface moments. -/

open MeasureTheory
namespace Cavity.Rellich
open Stress Jump Graded
noncomputable section

variable {X W I Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace I] [MeasurableSpace Y]
variable (v : VolumeData X) (wall : WallData W) (layer : InterfaceData I) (ends : Ends Y)
  {η k lo hi : ℝ}

def support (x : W) := wall.mult x none
def magnetic (x : W) := v.mu * tanSq (wall.ht x)
def electric (x : W) := wall.eps x * ‖wall.en x‖ ^ 2
def M := ∫ x, magnetic v wall x ∂wall.surface
def Mh := ∫ x, support wall x * magnetic v wall x ∂wall.surface
def Eh := ∫ x, support wall x * electric wall x ∂wall.surface

structure Measured (lo hi : ℝ) : Prop where
  mu_pos : 0 < v.mu
  eps_pos : ∀ᵐ x ∂wall.surface, 0 < wall.eps x
  U_pos : 0 < stored v
  low : 0 ≤ lo
  high : 0 < hi
  lower : ∀ᵐ x ∂wall.surface, lo ≤ support wall x
  upper : ∀ᵐ x ∂wall.surface, support wall x ≤ hi
  mi : Integrable (magnetic v wall) wall.surface
  ei : Integrable (electric wall) wall.surface
  mhi : Integrable (fun x => support wall x * magnetic v wall x) wall.surface
  ehi : Integrable (fun x => support wall x * electric wall x) wall.surface

end
end Cavity.Rellich

end
section

/-! A synchronous dipole mode in Cartesian coordinates. The common
factor exp(ikz) is removed. Fields are in impedance-normalized units. -/

namespace Cavity.Mode
open Stress Real
noncomputable section

def quad (k : ℝ) (u v : ℂ) := (k : ℂ)^2 * (u - v) / 4

def electric (k : ℝ) (u v x y : ℂ) : Field3 :=
  ![u + quad k u v * (x^2-y^2), 2 * quad k u v * x * y,
    Complex.I * k * (u-v) * x]

def magnetic (k : ℝ) (u v x y : ℂ) : Field3 :=
  ![-2 * quad k u v * x * y, v + quad k u v * (x^2-y^2),
    -Complex.I * k * (u-v) * y]

def electricJet (k : ℝ) (u v x y : ℂ) : Deriv3 :=
  ![![2 * quad k u v * x, 2 * quad k u v * y, Complex.I * k * (u-v)],
    ![-2 * quad k u v * y, 2 * quad k u v * x, 0],
    fun i => Complex.I * k * electric k u v x y i]

def magneticJet (k : ℝ) (u v x y : ℂ) : Deriv3 :=
  ![![-2 * quad k u v * y, 2 * quad k u v * x, 0],
    ![-2 * quad k u v * x, -2 * quad k u v * y, -Complex.I * k * (u-v)],
    fun i => Complex.I * k * magnetic k u v x y i]

end
end Cavity.Mode

end
section

namespace Cavity.Multiplet

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The form factor of a mode against the projected source. -/
def formFactor (V : ℝ) (x z : E) : ℝ :=
  ‖⟪x, z⟫‖ ^ 2 / V

/-- The normalized projected source, with the usual totalized inverse at zero. -/
def bright (z : E) : E :=
  (‖z‖ : ℂ)⁻¹ • z

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

end Finite

section Spectral

end Spectral

end

end Cavity.Multiplet

end
section

/-! The two window peaks separate as k₀ L grows. The estimates allow
both the length and the synchronous wavenumber to vary. The ramp width,
vacuum wavenumber and radius are held fixed. -/
namespace Cavity.Separation
open FinitePipe MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

def peak (L δ q x : ℝ) := window L δ (x-q)
def diag (W : ℝ → ℝ) (L δ q : ℝ) := ∫ x, peak L δ q x ^ 2 / W x
def cross (W : ℝ → ℝ) (L δ q : ℝ) := ∫ x, peak L δ q x * peak L δ q (-x) / W x

def majorant (C δ q x : ℝ) := C*(4+8/δ)/q^2 * (1+(x/q)^2)⁻¹

end
end Cavity.Separation

end
section

noncomputable section
namespace Cavity.Shapes

open Real
open scoped Interval

/-! Theorem 3(b). Shape factors for purely axial real electric fields.
The transverse half-width or disk radius is normalized to one. -/

/-- The numerator squares the signed mean of the field. -/
def shapeFactor {α : Type} (mean : (α → ℝ) → ℝ) (f : α → ℝ) : ℝ :=
  (mean f) ^ 2 / mean (fun x => f x ^ 2)

def lineMean (f : ℝ → ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, f u) / 2

def slabField (u : ℝ) : ℝ :=
  cos (π / 2 * u)

/-! ### Square cylinder -/

/-- The normalized iterated integral on the square of area four. -/
def squareMean (f : ℝ × ℝ → ℝ) : ℝ :=
  lineMean (fun u => lineMean (fun v => f (u, v)))

def squareField (p : ℝ × ℝ) : ℝ :=
  slabField p.1 * slabField p.2

/-! ### Circular cylinder -/

/-- The analytic input for the two Bessel functions. The derivative at
the origin is specified separately from the singular recurrence. -/
structure BesselData (J₀ J₁ : ℝ → ℝ) : Prop where
  zero₀ : J₀ 0 = 1
  zero₁ : J₁ 0 = 0
  deriv₀ : ∀ x, HasDerivAt J₀ (-J₁ x) x
  deriv₁ : ∀ x, HasDerivAt J₁
    (if x = 0 then 1 / 2 else J₀ x - J₁ x / x) x

variable {J₀ J₁ : ℝ → ℝ}

/-- The radial mean on the unit disk, with polar area density 2r. -/
def diskMean (f : ℝ → ℝ) : ℝ :=
  2 * (∫ r in (0 : ℝ)..1, r * f r)

end Cavity.Shapes

end
end
section

/-! Radial energy of the matched two-layer TE profile. A continuous
primitive avoids any regularity assumption on the derivative at zero. -/
namespace Cavity.CoreSphere
open Real Set
noncomputable section

def primitive (k r : ℝ) :=
  r * k^2 * (sin (k*r)^2 + profile k r ^ 2) - 3*k*sin (k*r)*profile k r

def bulkEnergy (R : ℝ) :=
  (4*π/3) * (4 * (∫ r in (0:ℝ)..1, profile (2*π) r ^ 2) +
    (∫ r in (1:ℝ)..R, profile π r ^ 2))

def wallEnergy (R : ℝ) := 8*π/(3*π^2) * slope π R ^ 2

end
end Cavity.CoreSphere

end
section

/-! Subluminal dipole minimax after radial integration. The positive
factor common to the two energies is suppressed. The argument allows
an arbitrary quadrature component y in the free amplitude. -/
namespace Cavity.Subluminal
noncomputable section

def electric (a b c x y : ℝ) := a + 2*b*x + c*(x^2+y^2)
def objective (a b c x y : ℝ) := max (electric a b c x y) (electric c b a x y)
def optimum (b c : ℝ) := max (-1) (-b/c)

end
end Cavity.Subluminal

end
section

/-! Symmetrization for a standing wave. The integration coordinate
here is the original axial frequency, before translating by k₀. -/
open MeasureTheory
open scoped ComplexConjugate
namespace Cavity.FinitePipe
noncomputable section

def symmetricWindow (p : ℂ) (g : ℝ → ℝ) (x : ℝ) :=
  (p * (g x : ℂ) + conj p * (g (-x) : ℂ)) / 2

end
end Cavity.FinitePipe

end
section

/-! Wall bounds in energy units. A capital M denotes the magnetic surface
integral including μ₀. A subscript h denotes multiplication by the support
function before integration. -/

namespace Cavity.Wall

noncomputable section

def geometric (η k U M : ℝ) := 2 * η * k * U / M
def participation (t er U E : ℝ) := t * E / (2 * er * U)

variable {η k U M E Mh Eh lo hi R t er : ℝ}

end
end Cavity.Wall

end
section

/-! A trapezoidal window as a moving average of a rectangular pulse.
The Fourier variable in the paper is angular frequency. -/
namespace Cavity.Window
open MeasureTheory Set Real
open scoped Convolution FourierTransform
noncomputable section

def box (d : ℝ) : ℝ → ℂ := (Icc (-(d/2)) (d/2)).indicator (fun _ => 1)

def ramp (L δ : ℝ) (x : ℝ) : ℂ :=
  (box δ ⋆[ContinuousLinearMap.mul ℂ ℂ] box (L+δ)) x / δ

/-- Length of the overlap of the two intervals in the convolution. -/
def overlap (L δ x : ℝ) :=
  max (min (δ/2) (x + (L+δ)/2) - max (-(δ/2)) (x - (L+δ)/2)) 0

end
end Cavity.Window

end

