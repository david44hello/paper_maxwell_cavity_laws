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

/-! ## Subluminal -/

section

namespace Cavity.Subluminal
noncomputable section

theorem paper_kick {β γ : ℝ} (g : γ^2*(1-β^2) = 1) (A B : ℂ) :
    let u := -Complex.I * γ/2 * (A + β*B)
    let v := -Complex.I * γ/2 * (β*A + B)
    2*Complex.I * γ * (u - β*v) = A := by
  sorry

theorem paper_in_range {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    -1 ≤ optimum b c ∧ optimum b c < 0 := by
  sorry

theorem paper_equal_split {a b c : ℝ} (hc : 0 < c) (h : c ≤ b) :
    optimum b c = -1 ∧ objective a b c (optimum b c) 0 = a - 2*b + c := by
  sorry

theorem paper_minimax {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    let s := optimum b c
    objective a b c s 0 + c*((x-s)^2 + y^2) ≤ objective a b c x y := by
  sorry

theorem paper_unique {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hba : b < a) (hca : c < a)
    (x y : ℝ) :
    objective a b c x y = objective a b c (optimum b c) 0 ↔ x = optimum b c ∧ y = 0 := by
  sorry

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
  sorry

theorem paper_component {ψ : ℝ} {n : ℤ} (e : Cylinder.Field) (r : ℝ)
    (_fiber : Integrable (e r 2) average) :
    density ψ (onlyZ e) (0,n) r = ‖coeff ψ (0,n) (e r 2)‖^2 := by
  sorry

theorem paper_axial_energy {ε L a k β ψ : ℝ} {n : ℤ} (e : Cylinder.Field)
    (tm : Monopole.Sector a k (k/β)) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1)
    (rep : ∀ r ∈ Ioo 0 a, coeff ψ (0,n) (e r 2) = tm.ez r)
    (_fibers : ∀ r ∈ Ioo 0 a, Integrable (e r 2) average) :
    modes (Cylinder.radial ε L a) ψ (onlyZ e) (0,n) =
      ε * Real.pi * a^2 * L / 4 * ‖tm.ez 0‖^2 * Series.radial (argument (k*a) β) := by
  sorry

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
  sorry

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
  sorry

theorem paper_symmetric (U ω Rs t : ℝ)
    (_energy : 0 < U) (_frequency : 0 < ω) : (matrix D H U ω Rs t).IsSymmetric := by
  sorry

theorem paper_quadratic (U ω Rs t : ℝ) (x : V)
    (_energy : 0 < U) (_frequency : 0 < ω) :
    ⟪x,matrix D H U ω Rs t x⟫_ℂ =
      ((participation D U x * t + Rs * ‖H x‖^2 / (2*ω*U) : ℝ) : ℂ) := by
  sorry

theorem paper_nonnegative {U ω Rs t : ℝ} (hu : 0 < U) (ho : 0 < ω)
    (hr : 0 < Rs) (ht : 0 < t) (x : V) :
    0 ≤ (⟪x,matrix D H U ω Rs t x⟫_ℂ).re := by
  sorry

variable {U ω μ η k lo hi Rs t : ℝ}

theorem paper_identification (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (Rs t : ℝ)
    (_frequency : 0 < ω) :
    LinerModes η k lo hi Rs t (participation D U) (matrix D H U ω Rs t).toLinearMap := by
  sorry

theorem paper_liner_eigenvalue (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    {z : ℂ} (hz : Module.End.HasEigenvalue (matrix D H U ω Rs t).toLinearMap z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ matrix D H U ω Rs t x = z • x ∧
      participation D U x * t + 2 * Rs / (η * k * hi) ≤ z.re := by
  sorry

theorem paper_right_eigenvector (geometry : Geometry H U μ η k lo hi)
    (hu : 0 < U) (hμ : 0 < μ) (scale : η*k = ω*μ) (hr : 0 < Rs) (ht : 0 < t)
    (K : V →L[ℂ] V) (hK : K.IsSymmetric) (x : V) (hx : ‖x‖ = 1) (z : ℂ)
    (mode : K x - (Complex.I/2) • matrix D H U ω Rs t x = z • x) :
    -2 * z.im = (⟪x,matrix D H U ω Rs t x⟫_ℂ).re ∧
      participation D U x * t + 2 * Rs / (η*k*hi) ≤ -2 * z.im := by
  sorry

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
  sorry

end Cavity.Rellich
end

/-! ## Anisotropic -/

section

namespace Cavity.Anisotropic
open Stress
noncomputable section

theorem paper_exchange (A : Tensor3) (sym : ∀ i j, A i j = A j i) (E F : Field3) :
    pairing E (applyTensor A F) = pairing F (applyTensor A E) := by
  sorry

theorem paper_electric_div (E D : Field3) (dE dD : Deriv3)
    (work : ∀ k, pairing E (dD k) = pairing (dE k) D) (i : Fin 3) :
    4 * tensorDiv (dElectric E D dE dD) i =
      2 * prodRe (E i) (fieldDiv dD) - 2 * crossRe D (curl dE) i := by
  sorry

theorem paper_cancellation (D H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * D i)) (i : Fin 3) :
    crossRe D (curl dE) i + μ * crossRe H (curl dH) i = 0 := by
  sorry

theorem paper_divergence (A : Tensor3) (sym : ∀ i j, A i j = A j i)
    (E H : Field3) (dE dH : Deriv3) (μ ω : ℝ)
    (ce : ∀ i, curl dE i = Complex.I * (ω:ℂ) * (μ:ℂ) * H i)
    (ch : ∀ i, curl dH i = -(Complex.I * (ω:ℂ) * applyTensor A E i))
    (de : fieldDiv (fun j => applyTensor A (dE j)) = 0)
    (dh : fieldDiv dH = 0) (i : Fin 3) :
    tensorDiv (fun l m n => dElectric E (applyTensor A E) dE
      (fun j => applyTensor A (dE j)) l m n + dStressPart μ 0 H dH l m n) i = 0 := by
  sorry

open Jump

theorem paper_normal_square (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * corr x y := by
  sorry

theorem paper_interface (A : FieldVec → FieldVec) (ε : ℝ) (he : 0 < ε)
    (dom : ∀ v, ε * fieldSq v ≤ work v (A v))
    (t : Tangent) (x y : ℂ) (normal : A (frame t x) none = (ε:ℂ) * y) :
    let E := frame t x
    let out := frame t y
    let jump := work E (A E) - ε * fieldSq E + ε * ‖x-y‖^2
    0 ≤ jump ∧
    (fun i => electricTraction E (A E) i - electricTraction out ((ε:ℂ) • out) i) =
      normalVec (-jump/4) := by
  sorry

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
  sorry

theorem paper_tail {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    y^2 * window L δ y ^ 2 * (1+|y|) ≤ 4+8/δ := by
  sorry

theorem paper_sinc_near : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc (0:ℝ) b, 1/2 ≤ sinc t := by
  sorry

theorem paper_diagonal_lower {W : ℝ → ℝ} {B b L δ q : ℝ}
    (hw : ∀ x, 0 < W x) (hb : 0 < b) (hB : 0 < B)
    (large : ∀ x, W x ≤ B) (hs : ∀ y ∈ Icc (0:ℝ) b, 1/2 ≤ sinc y)
    (hl : 0 < L) (hd : 0 < δ)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    b / (8*B) * L ≤ diag W L δ q := by
  sorry

theorem paper_far_peak {W : ℝ → ℝ} {C L δ q x : ℝ}
    (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (hx : x ≤ 0)
    (_weight : ∀ z, 0 < W z) :
    peak L δ q x ^ 2 / W x ≤ majorant C δ q x := by
  sorry

theorem paper_cross_bound {W : ℝ → ℝ} {C L δ q t : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hl : 0 < L) (hd : 0 < δ) (hq : 0 < q) (ht : 0 < t)
    (hi : Integrable (fun x => peak L δ q x ^ 2 / W x)) :
    2*t * |cross W L δ q| ≤ 2*t^2 * diag W L δ q +
      C*(4+8/δ) * (∫ x : ℝ, (1+x^2)⁻¹) / q := by
  sorry

theorem paper_decay {W : ℝ → ℝ} {C B δ : ℝ} (hw : ∀ x, 0 < W x)
    (he : ∀ x, W (-x) = W x) (hc : 0 < C) (hg : ∀ x, 1 / W x ≤ C * (1 + |x|))
    (hB : 0 < B) (large : ∀ x, W x ≤ B) (hd : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      Integrable (fun x => peak L δ q x ^ 2 / W x) →
      0 < diag W L δ q ∧ |cross W L δ q| < ε * diag W L δ q := by
  sorry

theorem paper_bounded {a k : ℝ} (ha : 0 < a) (hc : Continuous (PipeWeight.weight a k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, PipeWeight.weight a k x ≤ B := by
  sorry

theorem paper_relative {a k j δ ε : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ L q : ℝ, 0 < L → 0 < q → R < q*L →
      0 < diag (PipeWeight.weight a k) L δ q ∧
      |cross (PipeWeight.weight a k) L δ q| / diag (PipeWeight.weight a k) L δ q < ε := by
  sorry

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
  sorry

theorem paper_energy_decomposition (a k z : ℝ) :
    energy a k z = family 0 (arg a k z) * family 1 (arg a k z) +
      (k*a/2)^2 * trans (arg a k z) := by
  sorry

theorem paper_high_bounds {a k z : ℝ} (ht : 0 < arg a k z) :
    let s := √(arg a k z)
    π*a^2 * (1 - 1/s) ≤ s * weight a k z ∧
    s * weight a k z ≤ π*a^2 * (1 + (k*a/2)^2 / s) := by
  sorry

theorem paper_growth {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => √(arg a k z) / z) atTop (𝓝 (a/2)) := by
  sorry

theorem paper_high_frequency {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => z * weight a k z) atTop (𝓝 (2 * π * a)) := by
  sorry

theorem paper_high_negative {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Tendsto (fun z => -z * weight a k z) atBot (𝓝 (2 * π * a)) := by
  sorry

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
  sorry

theorem paper_outer {b a r : ℝ} (hab : b < a) (hr : a ≤ r) :
    cutoff b a =ᶠ[𝓝 r] fun _ => 0 := by
  sorry

theorem paper_lipschitz (a b : ℝ)
    (_gap : b < a) : ∃ K, LipschitzWith K (cutoff b a) := by
  sorry

theorem paper_supported (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    current dip b r θ - current dip c r θ = 0 ∧
    (fun s => potential dip μ b a s θ - potential dip μ c a s θ) =ᶠ[𝓝 r] fun _ => 0 := by
  sorry

theorem paper_supported_derivative (dip : Bool) {b c a r : ℝ} (μ θ : ℝ) (hb : 0 < b) (hbc : b < c)
    (hca : c < a) (hr : c < r) :
    HasDerivAt (fun s => potential dip μ b a s θ - potential dip μ c a s θ) 0 r := by
  sorry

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
  sorry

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
  sorry

theorem paper_weak_balance (test : Set (E × F)) (e : E) (h : F) (ce : F) (ch : E) (ω : ℝ)
    (hw : 0 < ω) (hne : e ≠ 0 ∨ h ≠ 0)
    (pec : (e,ce) ∈ closure test)
    (weak : ∀ t ∈ test, ⟪t.2,h⟫_ℂ = ⟪t.1,ch⟫_ℂ)
    (faraday : ce = (Complex.I * ω) • h) (ampere : ch = -(Complex.I * ω) • e) :
    ‖e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 ∧
    ‖h‖ ^ 2 / 4 = ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 4) / 2 ∧ 0 < ‖h‖ ^ 2 / 4 := by
  sorry

end Test
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem paper_dual_injective (J : V →L[ℂ] E) (hd : DenseRange J) (g : E)
    (hg : J.adjoint g = 0) : g = 0 := by
  sorry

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
  sorry

theorem paper_positive_resolvent (J : V →L[ℂ] E) (hd : DenseRange J)
    (hc : IsCompactOperator J) :
    let T := J.comp J.adjoint
    IsCompactOperator T ∧ (∀ x : E, x ≠ 0 → 0 < (⟪x,T x⟫_ℂ).re) ∧
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  sorry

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
  sorry

theorem paper_hom_shunt (e : HilbertBasis ℕ ℝ E) (j : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (hc : 0 < c) (he : 0 < ε) (vac : μ * ε * c^2 = 1)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n)
      (2 * ⟪j,μ • J (J.adjoint j)⟫) := by
  sorry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (C : V →ₗᵢ[ℝ] F)

theorem paper_weak_solution (z : E) (v : V) :
    ⟪C v,C (J.adjoint z)⟫ = ⟪J v,z⟫ := by
  sorry

theorem paper_least (z : E) :
    IsLeast {t : ℝ | ∃ H : F, (∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) ∧ t = ‖H‖^2}
      (‖C (J.adjoint z)‖^2) := by
  sorry

theorem paper_inverse_moment (e : HilbertBasis ℕ ℝ E) (z : E) (ω : ℕ → ℝ) (c vol : ℝ)
    (hc : 0 < c) (hv : 0 < vol) (hω : ∀ n, 0 < ω n) (hz : ‖z‖^2 = vol)
    (modes : ∀ n, J (J.adjoint (e n)) = (1 / (ω n / c)^2) • e n) :
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol) 1 ∧
    HasSum (fun n => ⟪e n,z⟫ ^ 2 / vol / ω n ^ 2) (‖C (J.adjoint z)‖^2 / (c^2 * vol)) := by
  sorry

theorem paper_split (z : E) (H : F) (K G M : Submodule ℝ F)
    [G.HasOrthogonalProjection] [M.HasOrthogonalProjection]
    (kernel : ∀ y, y ∈ K ↔ ∀ v, ⟪C v,y⟫ = 0)
    (grad : G ≤ K) (harm : M = K ⊓ Gᗮ)
    (source : ∀ v, ⟪C v,H⟫ = ⟪J v,z⟫) :
    H = C (J.adjoint z) + G.starProjection H + M.starProjection H ∧
    ‖H‖^2 = ‖C (J.adjoint z)‖^2 + ‖G.starProjection H‖^2 + ‖M.starProjection H‖^2 := by
  sorry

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
  sorry

end Cavity.Source
end

/-! ## Torus -/

section

open MeasureTheory UnitAddTorus
namespace Cavity.Torus
noncomputable section

theorem paper_unit_twist (ψ : ℝ) (x : Plane) : ‖twist ψ x‖ = 1 := by
  sorry

theorem paper_monomial (n : Fin 2 → ℤ) (x : Plane) :
    mFourier (-n) x = Complex.exp (-Complex.I *
      (2 * Real.pi * n 0 * coordinate x 0 + 2 * Real.pi * n 1 * coordinate x 1 : ℝ)) := by
  sorry

theorem paper_integral_coeff (ψ L : ℝ) (hL : L ≠ 0) (i : Index) (f : Plane → ℂ)
    (_fiber : Integrable f average) :
    coeff ψ i f = ∫ x, f x * Complex.exp (-Complex.I *
      ((i.1 : ℝ) * angle x + axial ψ L i * height L x : ℝ)) ∂average := by
  sorry

theorem paper_coefficient_eq (L : ℝ) (hL : L ≠ 0) (anti : Bool) (i : Index) (f : Plane → ℂ)
    (_fiber : Integrable f average) :
    coeff (if anti then Real.pi else 0) i f =
      Floquet.coefficient average angle (height L) L anti i f := by
  sorry

theorem paper_parseval (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    HasSum (fun i => ‖coeff ψ i f‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂average) := by
  sorry

variable {R : Type*} [MeasurableSpace R] (ρ : Measure R)

theorem paper_nonneg (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (i : Index)
    [SFinite ρ] (_energy : finite ρ f) :
    0 ≤ modes ρ ψ f i := by
  sorry

theorem paper_measurable_density (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) :
    AEStronglyMeasurable (density ψ f i) ρ := by
  sorry

theorem paper_fiber [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ) (hf : finite ρ f) :
    Integrable (fun p : R × Plane => ∑ j : Fin 3, ‖f p.1 j p.2‖ ^ 2) (ρ.prod average) ∧
    ∀ᵐ r ∂ρ, HasSum (fun i => density ψ f i r)
      (∫ x, ∑ j : Fin 3, ‖f r j x‖ ^ 2 ∂average) := by
  sorry

theorem paper_integrable_density [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) (i : Index) : Integrable (density ψ f i) ρ := by
  sorry

theorem paper_integrated [SFinite ρ] (ψ : ℝ) (f : R → Fin 3 → Plane → ℂ)
    (hf : finite ρ f) : HasSum (modes ρ ψ f) (energy ρ f) := by
  sorry

theorem paper_real_modes (L : ℝ) (hL : L ≠ 0) (anti : Bool) (f : R → Fin 3 → Plane → ℂ)
    [SFinite ρ] (_energy : finite ρ f) :
    modes ρ (if anti then Real.pi else 0) f =
      Floquet.harmonic average ρ angle (height L) L anti f := by
  sorry

theorem paper_expansion (ψ : ℝ) (f : Plane → ℂ) (hf : MemLp f 2 average) :
    ∃ g : Lp ℂ 2 average, g =ᵐ[average] (fun x => twist ψ x * f x) ∧
      HasSum (fun i => coeff ψ i f • mFourierLp 2 ((finTwoArrowEquiv ℤ).symm i)) g := by
  sorry

theorem paper_phase_selection {ψ : ℝ} (lo : -Real.pi < ψ) (hi : ψ ≤ Real.pi)
    (x y : ℝ) (nx : x ≠ 0)
    (bloch : (y:ℂ) = Complex.exp (ψ * Complex.I) * (x:ℂ)) :
    ψ = 0 ∨ ψ = Real.pi := by
  sorry

theorem paper_paired (ψ L : ℝ) (hL : L ≠ 0) (hψ : ψ = 0 ∨ ψ = Real.pi)
    (f : R → Fin 3 → Plane → ℂ) (b : ℂ) (hb : ‖b‖ = 1)
    (hf : ∀ᵐ r ∂ρ, ∀ j, ∀ᵐ x ∂average, f r j x = b * star (f r j x))
    [SFinite ρ] (_energy : finite ρ f) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      ∀ i, modes ρ ψ f (partner anti i) = modes ρ ψ f i := by
  sorry

theorem paper_floor [SFinite ρ] (σ : Measure R) [SFinite σ] (ψ : ℝ)
    (e h : R → Fin 3 → Plane → ℂ) (he : finite ρ e) (hh : finite σ h)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : energy ρ e + u = energy σ h + v) (s : Set Index) :
    2 * max (∑' i : s, modes ρ ψ e i) (∑' i : s, modes σ ψ h i) ≤
      2 * max (energy ρ e) (energy σ h) ∧
    2 * max (energy ρ e) (energy σ h) ≤ (energy ρ e + u) + (energy σ h + v) := by
  sorry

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
  sorry

theorem paper_integral_radial {ε L a : ℝ} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (g : ℝ → ℝ)
    (_integral : Integrable g (radial ε L a)) :
    (∫ r, g r ∂radial ε L a) =
      ε * Real.pi * L / 2 * ∫ r in (0:ℝ)..a, g r * r := by
  sorry

theorem paper_quadratures (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) (j : Fin 3)
    (_fiber : Integrable (f r j) average) :
    ‖cosine ψ n f r j‖ ^ 2 + ‖sine ψ n f r j‖ ^ 2 =
    2 * (‖coeff ψ (1,n) (f r j)‖ ^ 2 + ‖coeff ψ (-1,n) (f r j)‖ ^ 2) := by
  sorry

theorem paper_both (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ)
    (_fibers : ∀ j, Integrable (f r j) average) :
    polarized ψ n f false r + polarized ψ n f true r =
      2 * (density ψ f (1,n) r + density ψ f (-1,n) r) := by
  sorry

theorem paper_polarized_energy {a k ψ : ℝ} {n : ℤ} {e h : Field}
    {p : System a (Complex.I * k)} (hk : 0 < k) (rep : Represents ψ n e h p)
    {r : ℝ} (hr : r ∈ Ioo 0 a)
    (_fields : ∀ s ∈ Ioo 0 a, ∀ j, Integrable (e s j) average ∧ Integrable (h s j) average) :
    Real.pi * polarized ψ n e false r = Dipole.angular k r (p.er 0) (p.er 0 - p.hp 0) ∧
    Real.pi * polarized ψ n h true r = Dipole.angular k r (p.hp 0) (p.er 0 - p.hp 0) := by
  sorry

theorem paper_budget {ε L a k ψ : ℝ} (n : ℤ) (f : Field) (mag : Bool)
    (w P : ℂ) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hf : Torus.finite (radial ε L a) f)
    (eq : ∀ r ∈ Ioo 0 a, Real.pi * polarized ψ n f mag r = Dipole.angular k r w P)
    (_fibers : ∀ r ∈ Ioo 0 a, ∀ j, Integrable (f r j) average) :
    Dipole.bore ε L k a w P ≤
      modes (radial ε L a) ψ f (1,n) + modes (radial ε L a) ψ f (-1,n) := by
  sorry

theorem paper_backward {L ψ : ℝ} {e h : Field} {ρ : Measure ℝ} (hl : 0 < L)
    (hs : Standing ρ ψ e h)
    [SFinite ρ] (_energy : Torus.finite ρ e ∧ Torus.finite ρ h) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      (∀ i, modes ρ ψ e (partner anti i) = modes ρ ψ e i) ∧
      (∀ i, modes ρ ψ h (partner anti i) = modes ρ ψ h i) := by
  sorry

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
  sorry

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
  sorry

omit [CompleteSpace E] in
theorem paper_split_kernel (K G : Submodule ℂ E) [G.HasOrthogonalProjection] (incl : G ≤ K) :
    K = G ⊔ (K ⊓ Gᗮ) ∧ Disjoint G (K ⊓ Gᗮ) := by
  sorry

theorem paper_compact_inverse (T : E →L[ℂ] E) (curl : E → F)
    (green : ∀ x y : E, ⟪x,T y⟫_ℂ = ⟪curl x,curl y⟫_ℂ)
    (compact : IsCompactOperator T) :
    T.IsSymmetric ∧ (⨆ z : ℂ, End.eigenspace (T : End ℂ E) z)ᗮ = ⊥ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (End.eigenspace (T : End ℂ E) z) := by
  sorry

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
  sorry

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] in
theorem paper_wall_positive {W : Type*} [NormedAddCommGroup W] (e : E) (h : H)
    (tangential : W) (hne : e ≠ 0 ∨ h ≠ 0)
    (extension : tangential = 0 → e = 0 ∧ h = 0) :
    0 < ‖tangential‖ ^ 2 := by
  sorry

theorem paper_source_orthogonal (z : E) (potential : H)
    (kernel : Submodule ℂ E) (curl : E → H)
    (zeroCurl : ∀ v ∈ kernel, curl v = 0)
    (green : ∀ v ∈ kernel, ⟪v,z⟫_ℂ = ⟪curl v,potential⟫_ℂ) :
    z ∈ kernelᗮ := by
  sorry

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
  sorry

theorem paper_projected (m : Cell) (s : Set Index) :
    m.energy = 2 * max m.electric.total m.magnetic.total ∧
    2 * max m.electric.bore m.magnetic.bore ≤ m.energy ∧
    2 * max (∑' i : s, m.electric.mode i) (∑' i : s, m.magnetic.mode i) ≤
      2 * max m.electric.bore m.magnetic.bore := by
  sorry

theorem paper_doubled (m : Cell) (i : Index) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period i ≠ 0)
    (he : m.electric.mode (partner anti i) = m.electric.mode i)
    (hh : m.magnetic.mode (partner anti i) = m.magnetic.mode i) :
    4 * max (m.electric.mode i) (m.magnetic.mode i) ≤ m.energy := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem paper_multiplier_divergence (h : MaxwellAt ε μ ω g E H dE dH)
    (X : Real3) (J : Tensor3) :
    fluxDiv (stress ε μ E H) (dStress ε μ g E H dE dH) X J =
      contract (stress ε μ E H) J - (∑ i, X i * g i) * absSq E / 4 := by
  sorry

theorem paper_radial_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) radialJacobian =
      (ε * absSq E + μ * absSq H) / 4 := by
  sorry

theorem paper_cylindrical_contraction (ε μ : ℝ) (E H : Field3) :
    -contract (stress ε μ E H) cylindricalJacobian =
      (ε * Complex.normSq (E 2) + μ * Complex.normSq (H 2)) / 2 := by
  sorry

theorem paper_slab_contraction (ε μ : ℝ) (e h : ℂ) :
    -4 * stress ε μ ![0,0,e] ![0,h,0] 0 0 =
      ε * Complex.normSq e + μ * Complex.normSq h := by
  sorry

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
  sorry

theorem paper_jump_eq {εi εo : ℝ} (hi : 0 < εi) (ho : 0 < εo)
    (μ : ℝ) (e : Tangent) (D : ℂ) (H : FieldVec) :
    jump εi εo μ e D H =
      normalVec (-((εi - εo) / 4) * (tanSq e + ‖D‖ ^ 2 / (εi * εo))) := by
  sorry

variable {α : Type*} [MeasurableSpace α] (σ : Measure α)

theorem paper_integral_end_flux_cancel (ε : α → ℝ) (μ : ℝ) (X : α → RealVec)
    (E H : α → FieldVec) (u : α → ℂ) (hu : ∀ᵐ x ∂σ, ‖u x‖ = 1)
    (_flux : Integrable
      (fun x => flux (X x) (traction (ε x) μ (E x) (H x))) σ) :
    (∫ x, flux (X x) (traction (ε x) μ
      (phase (u x) (E x)) (phase (u x) (H x))) ∂σ) -
    (∫ x, flux (X x) (traction (ε x) μ (E x) (H x)) ∂σ) = 0 := by
  sorry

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
  sorry

theorem paper_radial (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian) :
    surfaceStress wall v.mu + interfaceStress layer - (∫ x, grading v x ∂v.vol) =
      4 * stored v := by
  sorry

theorem paper_cylindrical (r : Regular v wall layer ends)
    (jac : ∀ᵐ x ∂v.vol, v.jac x = cylindricalJacobian)
    (empty : interfaceStress layer = 0)
    (hom : ∀ᵐ x ∂v.vol, v.g x = 0) :
    surfaceStress wall v.mu = 2 * longitudinal v := by
  sorry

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
  sorry

theorem paper_recurrence (t : ℝ) :
    family 0 t = family 1 t + t * family 2 t := by
  sorry

theorem paper_ordinary : Shapes.BesselData (first (-1)) (second (-1)) := by
  sorry

theorem paper_construction : ∃ p : Bessel.Pair, p.I₀ = first 1 ∧ p.I₁ = second 1 ∧
    Nonempty p.Taylor := by
  sorry

theorem paper_modified_lommel {x : ℝ} (hx : 0 < x) :
    2 / x^2 * (∫ t in (0:ℝ)..x, t * first 1 t ^ 2) =
      first 1 x ^ 2 - second 1 x ^ 2 ∧
    2 / x^2 * (∫ t in (0:ℝ)..x, t * second 1 t ^ 2) =
      second 1 x ^ 2 - first 1 x ^ 2 + 2 / x * first 1 x * second 1 x := by
  sorry

theorem paper_capacitive (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    eFactor ka x - hFactor ka x = 2 / x * first 1 x * second 1 x ∧
    0 < eFactor ka x - hFactor ka x := by
  sorry

theorem paper_light_line (ka : ℝ) :
    Tendsto (fun β => eFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (1 + ka^2/8)) ∧
    Tendsto (fun β => hFactor ka (argument ka β)) (𝓝[<] 1) (𝓝 (ka^2/8)) ∧
    Tendsto (fun β => eFactor ka (argument ka β) - hFactor ka (argument ka β))
      (𝓝[<] 1) (𝓝 1) := by
  sorry

theorem paper_disk {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) (hn : second (-1) j ≠ 0) :
    Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 := by
  sorry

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
  sorry

theorem paper_positive {d : ℝ} (hd : 0 ≤ d) (r : ℝ) : u d r ≠ 0 := by
  sorry

namespace Sector
variable {a k z : ℝ} (s : Sector a k z)

theorem paper_reduction (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = -(Complex.I * z) * s.magnetic r ∧
    s.hp r = -(Complex.I * k) * s.magnetic r ∧
    HasDerivAt s.ez (((z^2-k^2:ℝ):ℂ) * s.magnetic r) r ∧
    HasDerivAt (fun x : ℝ => (x:ℂ) * s.magnetic x) ((r:ℂ) * s.ez r) r := by
  sorry

theorem paper_profiles (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    s.ez r = s.ez 0 * u (z^2-k^2) r ∧
    s.er r = -(Complex.I * z) * (s.ez 0 * v (z^2-k^2) r) ∧
    s.hp r = -(Complex.I * k) * (s.ez 0 * v (z^2-k^2) r) := by
  sorry

theorem paper_norms (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    ‖s.ez r‖^2 = ‖s.ez 0‖^2 * u (z^2-k^2) r ^ 2 ∧
    ‖s.er r‖^2 = z^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 ∧
    ‖s.hp r‖^2 = k^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 := by
  sorry

end Sector
open Torus MeasureTheory

theorem paper_weight {a k z ψ : ℝ} {n : ℤ} {e : Cylinder.Field} {tm te : Sector a k z}
    (hk : 0 < k) (rep : Projects ψ n e tm te) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    density ψ e (0,n) r * r =
      ‖tm.ez 0‖^2 * (r * u (z^2-k^2) r ^ 2) +
      (z^2 * ‖tm.ez 0‖^2 + k^2 * ‖te.ez 0‖^2) * (r * v (z^2-k^2) r ^ 2) := by
  sorry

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
  sorry

theorem paper_synchronous {ε L a k β ψ : ℝ} {n : ℤ} {e : Cylinder.Field}
    {tm te : Sector a k (k/β)} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) (rep : Projects ψ n e tm te)
    (_fibers : ∀ r ∈ Set.Ioo 0 a, ∀ j, Integrable (e r j) average) :
    modes (Cylinder.radial ε L a) ψ e (0,n) =
      ε * Real.pi * a^2 * L / 4 *
        (‖tm.ez 0‖^2 * Series.eFactor (k*a) (argument (k*a) β) +
         ‖te.ez 0‖^2 * Series.hFactor (k*a) (argument (k*a) β)) := by
  sorry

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
  sorry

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
  sorry

theorem paper_regular_solution {d a : ℝ} (e w : ℝ → ℝ)
    (he : ContinuousOn e (Icc 0 a)) (hw : ContinuousOn w (Icc 0 a))
    (de : ∀ r ∈ Ioo 0 a, HasDerivAt e (d * w r) r)
    (dw : ∀ r ∈ Ioo 0 a, HasDerivAt (fun s => s * w s) (r * e r) r)
    (hn : ∀ r ∈ Icc 0 a, u d r ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    e r = e 0 * u d r ∧ (0 < r → w r = e 0 * v d r) := by
  sorry

theorem paper_long_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * u d r ^ 2) = a^2/2 * long (t d a) := by
  sorry

theorem paper_trans_integral (d a : ℝ) :
    (∫ r in (0:ℝ)..a, r * v d r ^ 2) = a^4/8 * trans (t d a) := by
  sorry

theorem paper_weighted_energy (z k a : ℝ) :
    2 * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
         z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2) =
    a^2 * energy a k z := by
  sorry

theorem paper_factor_identity {k a z x : ℝ} (h : arg a k z = x^2/4) :
    energy a k z = eFactor (k*a) x ∧
    (k*a/2)^2 * PipeWeight.trans (arg a k z) = hFactor (k*a) x := by
  sorry

theorem paper_at_velocity {k a β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    arg a k (k/β) = argument (k*a) β ^ 2 / 4 := by
  sorry

theorem paper_pipe_normalization {a k z : ℝ}
    (_regular : u (z^2-k^2) a ≠ 0) :
    (2 * Real.pi * ((∫ r in (0:ℝ)..a, r * u (z^2-k^2) r ^ 2) +
        z^2 * ∫ r in (0:ℝ)..a, r * v (z^2-k^2) r ^ 2)) /
        u (z^2-k^2) a ^ 2 = weight a k z := by
  sorry

theorem paper_energy_factors {a k β : ℝ} (hb : 0 < β) (hl : β ≤ 1) :
    let z := k/β
    let d := z^2-k^2
    2 * ((∫ r in (0:ℝ)..a, r * u d r ^ 2) + z^2 * ∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * eFactor (k*a) (argument (k*a) β) ∧
    2 * k^2 * (∫ r in (0:ℝ)..a, r * v d r ^ 2) =
      a^2 * hFactor (k*a) (argument (k*a) β) := by
  sorry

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
  sorry

end
end Cavity.Radial
end

/-! ## Zero -/

section

open Set Filter
open scoped Topology
namespace Cavity.Series

theorem paper_first_root : ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j := by
  sorry

theorem paper_simple {j : ℝ} (hj : 0 < j) (hz : first (-1) j = 0) :
    second (-1) j ≠ 0 := by
  sorry

theorem paper_disk_benchmark :
    ∃ j, IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j ∧
      Shapes.shapeFactor Shapes.diskMean (fun r => first (-1) (j * r)) = 4 / j ^ 2 := by
  sorry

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
  sorry

theorem paper_lommel₁ {x : ℝ} (hx : 0 < x) :
    2 / x ^ 2 * (∫ t in (0 : ℝ)..x, t * p.I₁ t ^ 2) =
      p.I₁ x ^ 2 - p.I₀ x ^ 2 + 2 / x * p.I₀ x * p.I₁ x := by
  sorry

theorem paper_phi_of_kinematics {ka x β γ : ℝ} (hx : 0 < x)
    (hγ : γ ^ 2 - β ^ 2 * γ ^ 2 = 1) (hk : β ^ 2 * γ ^ 2 = (ka / x) ^ 2) :
    p.phiE ka x = p.A x + γ ^ 2 * p.B x ∧
    p.phiH ka x = β ^ 2 * γ ^ 2 * p.B x := by
  sorry

theorem paper_phi_sub_of_pos (ka : ℝ) {x : ℝ} (hx : 0 < x) :
    p.phiE ka x - p.phiH ka x = 2 / x * p.I₀ x * p.I₁ x := by
  sorry

theorem paper_phi_sub_zero (ka : ℝ) : p.phiE ka 0 - p.phiH ka 0 = 1 := by
  sorry

theorem paper_phi_sub_pos (ka : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.phiE ka x - p.phiH ka x := by
  sorry

theorem paper_phi_pos {ka x : ℝ} (hk : 0 < ka) (hx : 0 ≤ x) :
    0 < p.phiE ka x ∧ 0 < p.phiH ka x := by
  sorry

end Pair
end Cavity.Bessel
end

/-! ## Acceleration -/

section

namespace Cavity

theorem paper_exterior_balance (m : Cell) :
    m.magnetic.exterior - m.electric.exterior = m.electric.bore - m.magnetic.bore := by
  sorry

theorem paper_dual_difference (area eps mu ampE ampH phiE phiH : ℝ) :
    area / 4 * (eps * ampE * phiE + mu * ampH * phiH) -
    area / 4 * (eps * ampE * phiH + mu * ampH * phiE) =
    area / 4 * (eps * ampE - mu * ampH) * (phiE - phiH) := by
  sorry

theorem paper_capacitive (area eps : ℝ) (amp : ℂ) (phiE phiH : ℝ)
    (ha : 0 < area) (he : 0 < eps) (hv : amp ≠ 0) (hd : phiH < phiE) :
    0 < area / 4 * eps * ‖amp‖ ^ 2 * phiE - area / 4 * eps * ‖amp‖ ^ 2 * phiH := by
  sorry

namespace Acceleration
variable {m : Cell} (a : Acceleration m)

theorem paper_ratio : a.ceiling false = 2 * a.ceiling true := by
  sorry

theorem paper_bound : a.impedance ≤ a.ceiling a.standing := by
  sorry

theorem paper_length_bound : a.impedance / a.length ≤
    wave a.standing * (a.eta * a.k) / (Real.pi * (a.k * a.radius) ^ 2 * a.phiE) := by
  sorry

theorem paper_strict (hv : a.voltage ≠ 0)
    (continuation : m.electric.exterior = 0 → a.voltage = 0) :
    a.impedance < a.ceiling a.standing := by
  sorry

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
  sorry

theorem paper_physical_arguments {ka β : ℝ} (hk : 0 < ka) (hb : 0 < β) (hl : β < 1) :
    0 < argument ka β ∧
    (1 / √(1 - β^2))^2 - β^2 * (1 / √(1 - β^2))^2 = 1 ∧
    β^2 * (1 / √(1 - β^2))^2 = (ka / argument ka β)^2 := by
  sorry

theorem paper_accelerated {m : Cell} (a : Acceleration m) (p : Bessel.Pair)
    (β : ℝ) (hphi : a.phiE = p.phiE (a.k * a.radius) (argument (a.k * a.radius) β))
    (_speed : 0 < β ∧ β ≤ 1) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) ∧
    a.impedance / a.length ≤ wave a.standing * (a.eta * a.k) /
      (π * (a.k * a.radius) ^ 2 * p.phiE (a.k * a.radius) (argument (a.k * a.radius) β)) := by
  sorry

theorem paper_light_speed {m : Cell} (a : Acceleration m)
    (hphi : a.phiE = 1 + (a.k * a.radius)^2 / 8) :
    a.impedance ≤ wave a.standing * (a.eta * (a.k * a.length)) /
      (π * (a.k * a.radius)^2 * (1 + (a.k * a.radius)^2 / 8)) := by
  sorry

theorem paper_equal_split (u v : ℂ) :
    u + v = 0 ↔ u = (u-v) / 2 ∧ -v = (u-v) / 2 := by
  sorry

theorem paper_pure_penalty (x : ℝ) : 0 < Dipole.poly x 12 / Dipole.poly x 48 ∧
    Dipole.poly x 12 / Dipole.poly x 48 < 1 := by
  sorry

theorem paper_subwavelength :
    Tendsto (fun x => Dipole.poly x 48 / Dipole.poly x 12) (𝓝[>] 0) (𝓝 4) := by
  sorry

theorem paper_penalty_at_example :
    3.665 < Dipole.poly 0.352 48 / Dipole.poly 0.352 12 ∧
    Dipole.poly 0.352 48 / Dipole.poly 0.352 12 < 3.675 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem paper_terminal_bound {f h : ℝ → ℝ} {k a M δ β lam B : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hβ : 0 < β) (hl : |lam| ≤ B)
    (fc : ContinuousOn f (Icc 0 1)) (hc : ContinuousOn h (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (-k * (lam - δ/β^2) * h t) t)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (δ * (k*f t - h t / (a+δ*t))) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ |h t| ≤ M) :
    |f 1 - (f 0 - k*lam*h 0)| ≤ (k*B*(k*M+M/a) + k*M/β^2) * δ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem paper_matching {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) :
    0 < Radial.u ((k/β)^2-k^2) a ∧ 0 < k * Radial.v ((k/β)^2-k^2) a := by
  sorry

theorem paper_synchronous_root {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    lambda0 (Radial.u 0 a) k (k * Radial.v 0 a) = 2/(k^2*a) := by
  sorry

theorem paper_jacket_root {k a κ : ℝ} (hκ : 0 < κ)
    (_positive : 0 < k ∧ 0 < a) :
    lambda0 (Radial.u (κ^2) a) k (k * Radial.v (κ^2) a) =
      κ * Series.first 1 (κ*a) / (k^2 * Series.second 1 (κ*a)) := by
  sorry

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
  sorry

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
  sorry

include w in
theorem paper_cost_integrable {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) :
    Integrable (fun y => window L δ y ^ 2 / W y) := by
  sorry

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
  sorry

end
end Cavity.FinitePipe
end

/-! ## PipeWeight -/

section

namespace Cavity.PipeWeight
open Series Set Real MeasureTheory
noncomputable section

theorem paper_trans_nonneg (t : ℝ) : 0 ≤ trans t := by
  sorry

theorem paper_long_lower {t : ℝ} (ht : 0 ≤ t) : 1 ≤ long t := by
  sorry

theorem paper_cross_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t * family 1 t ≤ 2 * long t := by
  sorry

theorem paper_ratio_bound {t : ℝ} (ht : 0 ≤ t) :
    family 0 t ^ 2 ≤ (1 + 2 * √t) * long t := by
  sorry

theorem paper_regular_denominator {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    family 0 (arg a k z) ≠ 0 := by
  sorry

theorem paper_comparison {a k z : ℝ} (ha : 0 < a) :
    family 0 (arg a k z) ^ 2 ≤ (1 + a*|z|) * energy a k z := by
  sorry

theorem paper_positive {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    0 < weight a k z := by
  sorry

theorem paper_reciprocal {a k z : ℝ} (ha : 0 < a) (hn : family 0 (arg a k z) ≠ 0) :
    1 / weight a k z ≤ (1 + a * |z|) / (π * a^2) := by
  sorry

theorem paper_continuous_weight {a k : ℝ}
    (hn : ∀ z, family 0 (arg a k z) ≠ 0) : Continuous (weight a k) := by
  sorry

theorem paper_translated {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (k₀ : ℝ) :
    Nonempty (FinitePipe.Weight (fun y => weight a k (y+k₀))) := by
  sorry

theorem paper_light_line {a k z : ℝ} (he : z^2 = k^2) :
    weight a k z = π*a^2*(1 + (k*a)^2/8) := by
  sorry

theorem paper_center (a k : ℝ)
    (_regular : first (-1) (k*a) ≠ 0) :
    weight a k 0 = π*a^2 * (first (-1) (k*a)^2 + second (-1) (k*a)^2) /
      first (-1) (k*a)^2 := by
  sorry

theorem paper_exterior {a k z x : ℝ} (hx : 0 < x) (h : arg a k z = x^2/4) :
    weight a k z = π*a^2 * eFactor (k*a) x / first 1 x ^ 2 := by
  sorry

theorem paper_denominator_pos {a k j : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ first (-1) x = 0} j) (cut : k*a < j) (z : ℝ) :
    0 < family 0 (arg a k z) := by
  sorry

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
  sorry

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
  sorry

theorem paper_flat {L δ x : ℝ} (hd : 0 < δ) (hx : |x| ≤ L/2) : ramp L δ x = 1 := by
  sorry

theorem paper_support {L δ x : ℝ} (hx : L/2 + δ < |x|)
    (_width : 0 < δ) (_length : 0 < L) : ramp L δ x = 0 := by
  sorry

theorem paper_transform_box {d : ℝ} (hd : 0 < d) (y : ℝ) :
    𝓕 (box d) (-y/(2*π)) = ((d * sinc (d*y/2) : ℝ) : ℂ) := by
  sorry

theorem paper_transform {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) (y : ℝ) :
    𝓕 (ramp L δ) (-y/(2*π)) = (FinitePipe.window L δ y : ℂ) := by
  sorry

theorem paper_formula (L δ x : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : ramp L δ x = ↑(overlap L δ x) / (δ:ℂ) := by
  sorry

theorem paper_lipschitz (L δ : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : ∃ K, LipschitzWith K (ramp L δ) := by
  sorry

theorem paper_compact (L δ : ℝ)
    (_width : 0 < δ) (_length : 0 < L) : HasCompactSupport (ramp L δ) := by
  sorry

theorem paper_pairing {L : ℝ} (hl : 0 < L) (F : ℝ → ℂ) (T : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    (total : T 1 = F 0)
    (vanish : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → (∀ x, |x| ≤ L/2 → g x = 0) → T g = 0)
    (duality : ∀ g : ℝ → ℂ, (∃ K, LipschitzWith K g) → HasCompactSupport g →
      (∫ y, F y * 𝓕 g (-y/(2*π))) = ((2 * π : ℝ) : ℂ) * T g) (δ : ℝ) (hd : 0 < δ)
    (_product : Integrable (fun y => F y * (FinitePipe.window L δ y : ℂ))) :
    (∫ y, F y * (FinitePipe.window L δ y : ℂ)) = ((2 * π : ℝ) : ℂ) * F 0 := by
  sorry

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
  sorry

theorem paper_radial_limit (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j) :
    Tendsto s.ez (𝓝[<] a) (𝓝 (s.ez 0 * u (z^2-k^2) a)) := by
  sorry

theorem paper_slice (s : Sector a k z) (ha : 0 < a) (hk : 0 < k)
    (hj : IsLeast {x : ℝ | 0 < x ∧ Series.first (-1) x = 0} j) (cut : k*a < j)
    {F : ℂ} (trace : Tendsto s.ez (𝓝[<] a) (𝓝 F)) :
    sectionEnergy s = PipeWeight.weight a k z * ‖F‖^2 := by
  sorry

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
  sorry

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
  sorry

theorem paper_real_pairing {F : ℝ → ℂ} {p : ℂ} {g : ℝ → ℝ} {z : ℝ}
    (symm : ∀ x, F (-x) = conj (F x))
    (hi : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    (∫ x, F x * symmetricWindow p g x) = (z : ℂ) := by
  sorry

theorem paper_cross_integrable {W g : ℝ → ℝ} (hw : ∀ x, 0 < W x)
    (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => g x * g (-x) / W x) := by
  sorry

theorem paper_symmetric_cost {W g : ℝ → ℝ} {p : ℂ} (hp : ‖p‖ = 1)
    (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g) (he : ∀ x, W (-x) = W x)
    (hi : Integrable (fun x => g x ^ 2 / W x)) :
    Integrable (fun x => ‖symmetricWindow p g x‖ ^ 2 / W x) ∧
    (∫ x, ‖symmetricWindow p g x‖ ^ 2 / W x) ≤
      ((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2 := by
  sorry

theorem paper_weighted_complex {W : ℝ → ℝ} (F g : ℝ → ℂ)
    (hp : ∀ y, 0 < W y)
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (hg : Integrable (fun y => ‖g y‖ ^ 2 / W y))
    {A : ℝ} (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A)
    (_product : Integrable (fun y => F y * g y)) :
    ‖∫ y, F y * g y‖ ^ 2 ≤ A * (∫ y, ‖g y‖ ^ 2 / W y) := by
  sorry

theorem paper_standing_tightening {F : ℝ → ℂ} {p : ℂ} {g W : ℝ → ℝ} {z A : ℝ}
    (hp : ‖p‖ = 1) (hw : ∀ x, 0 < W x) (hc : Continuous W) (hg : Continuous g)
    (he : ∀ x, W (-x) = W x) (hi : Integrable (fun x => g x ^ 2 / W x))
    (hf : Integrable (fun y => W y * ‖F y‖ ^ 2))
    (ha : 0 < A) (hb : (∫ y, W y * ‖F y‖ ^ 2) ≤ A)
    (symm : ∀ x, F (-x) = conj (F x))
    (hfg : Integrable (fun x => F x * (g x : ℂ)))
    (phase : p * (∫ x, F x * (g x : ℂ)) = (z : ℂ)) :
    z ^ 2 ≤ A * (((∫ x, g x ^ 2 / W x) + |∫ x, g x * g (-x) / W x|)/2) := by
  sorry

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
  sorry

theorem paper_field_derivatives (k : ℝ) (u v x y : ℂ) (i : Fin 3) :
    HasDerivAt (fun t => electric k u v t y i) (electricJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => electric k u v x t i) (electricJet k u v x y 1 i) y ∧
    HasDerivAt (fun t => magnetic k u v t y i) (magneticJet k u v x y 0 i) x ∧
    HasDerivAt (fun t => magnetic k u v x t i) (magneticJet k u v x y 1 i) y := by
  sorry

theorem paper_kick (k : ℝ) (u v : ℂ) :
    electric k u v 0 0 0 - magnetic k u v 0 0 1 = u-v ∧
    HasDerivAt (fun x => electric k u v x 0 2) (Complex.I * k * (u-v)) 0 := by
  sorry

theorem paper_angular_integral (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      (‖w + d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * cos θ ^ 2 +
        ‖w - d‖ ^ 2 * sin θ ^ 2) = Dipole.angular k r w p := by
  sorry

theorem paper_angular_magnetic (k r : ℝ) (w p : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * p
    (∫ θ in (0:ℝ)..2*π,
      ‖w + d‖ ^ 2 * cos θ ^ 2 +
      (‖w - d‖ ^ 2 + k^2 * r^2 * ‖p‖^2) * sin θ ^ 2) =
      Dipole.angular k r w p := by
  sorry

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
  sorry

theorem paper_transverse_balance (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r + s.ep r = s.hp r - s.hr r := by
  sorry

theorem paper_differences (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    s.er r - s.hp r = s.er 0 - s.hp 0 ∧ s.er r - s.ep r = 2 * s.er 0 := by
  sorry

theorem paper_longitudinal (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.ez r = K * (s.er 0 - s.hp 0) * r ∧ s.hz r = -K * (s.er 0 - s.hp 0) * r := by
  sorry

theorem paper_radial (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = s.er 0 - K^2 * (s.er 0 - s.hp 0) * (r:ℂ)^2 / 4 := by
  sorry

theorem paper_complete {k : ℝ} (hk : k ≠ 0) (p : System a (Complex.I * k))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    let u := p.er 0
    let v := p.hp 0
    let d := Mode.quad k u v * (r:ℂ)^2
    p.ez r = Complex.I * k * (u-v) * r ∧ p.hz r = -Complex.I * k * (u-v) * r ∧
    p.er r = u + d ∧ p.ep r = -u + d ∧ p.hr r = v - d ∧ p.hp r = v + d := by
  sorry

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
  sorry

theorem paper_magnetic_energy (k r θ : ℝ) (u v : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (u-v)
    absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ))) =
      ‖v+d‖ ^ 2 * cos θ ^ 2 + (‖v-d‖ ^ 2 + k^2 * r^2 * ‖u-v‖^2) * sin θ ^ 2 := by
  sorry

theorem paper_angular_from_fields (k r : ℝ) (u v : ℂ) :
    (∫ θ in (0:ℝ)..2*π, absSq (electric k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r u (u-v) ∧
    (∫ θ in (0:ℝ)..2*π, absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r v (u-v) := by
  sorry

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
  sorry

theorem paper_partner_budget (p : Spectrum) (n : ℤ) (anti : Bool) (period : ℝ)
    (hk : axial (if anti then Real.pi else 0) period (0,n) ≠ 0)
    (h : ∀ i, p.mode (partner anti i) = p.mode i) :
    ∃ r : ℤ, n ≠ r ∧ p.mode (1,r) = p.mode (-1,n) ∧ p.mode (-1,r) = p.mode (1,n) := by
  sorry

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
  sorry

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
  sorry

theorem paper_imbalance (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    (bore ε L k a v E < bore ε L k a u E ↔ 0 < phase E s) ∧
    (bore ε L k a u E < bore ε L k a v E ↔ phase E s < 0) ∧
    (bore ε L k a u E = bore ε L k a v E ↔ phase E s = 0) := by
  sorry

theorem paper_bore_max (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * cusp (k * a) E s := by
  sorry

theorem paper_unique_minimum (ε L k a : ℝ) (hE : E = u - v) (hs : s = u + v)
    (hp : 0 < boreScale ε L a) :
    boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ≤
      max (bore ε L k a u E) (bore ε L k a v E) ∧
    (max (bore ε L k a u E) (bore ε L k a v E) =
      boreScale ε L a * (poly (k * a) 12 / 48 * ‖E‖ ^ 2) ↔ s = 0) := by
  sorry

variable {ε L k a η ω σ U : ℝ}

theorem paper_cusp_bound (h : Inputs ε L k a η ω σ U u v E s V) :
    1 / σ * (π * (k * a) ^ 2 / (η * (k * L))) *
      bracket (k * a) L E s V ≤ ω * U := by
  sorry

theorem paper_universal_ceiling (h : Inputs ε L k a η ω σ U u v E s V) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 12 := by
  sorry

theorem paper_pure_ceiling (h : Inputs ε L k a η ω σ U u v E s V)
    (hpure : v = 0 ∨ u = 0) :
    ‖V‖ ^ 2 / (ω * U) ≤ ceiling σ η (k * L) (k * a) 48 := by
  sorry

theorem paper_ceiling_ratio {t x : ℝ} (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : t ≠ 0) (hx : x ≠ 0) :
    ceiling σ η t x 48 / ceiling σ η t x 12 = poly x 12 / poly x 48 := by
  sorry

theorem paper_ceiling_ratio_limit (t : ℝ → ℝ) (hσ : σ ≠ 0) (hη : η ≠ 0)
    (ht : ∀ x : ℝ, x ≠ 0 → t x ≠ 0) :
    Tendsto (fun x => ceiling σ η (t x) x 48 / ceiling σ η (t x) x 12)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
  sorry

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
  sorry

theorem paper_weight_upper {h f : X → ℝ} {hi : ℝ}
    (hu : ∀ᵐ x ∂μ, h x ≤ hi) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (i : Integrable f μ) (iw : Integrable (fun x => h x * f x) μ) :
    (∫ x, h x * f x ∂μ) ≤ hi * ∫ x, f x ∂μ := by
  sorry

theorem paper_graded_estimate {q e : X → ℝ} {α U : ℝ}
    (hq : ∀ᵐ x ∂μ, -q x ≤ α) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (i : Integrable e μ) (iw : Integrable (fun x => q x * e x) μ)
    (equip : (∫ x, e x ∂μ) = 2 * U) :
    -2 * α * U ≤ ∫ x, q x * e x ∂μ := by
  sorry

theorem paper_reentrant {h e : X → ℝ} (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (neg : (∫ x, h x * e x ∂μ) < 0) :
    ∃ x, h x < 0 ∧ 0 < e x := by
  sorry

theorem paper_interface_zero {s t d : X → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (ht : ∀ᵐ x ∂μ, 0 ≤ t x) (hd : ∀ᵐ x ∂μ, 0 ≤ d x)
    (i : Integrable (fun x => s x * (t x + d x / (a*b))) μ) :
    (∫ x, s x * (t x + d x / (a*b)) ∂μ) = 0 ↔
      ∀ᵐ x ∂μ, 0 < s x → t x = 0 ∧ d x = 0 := by
  sorry

theorem paper_peak_integral {h m : X → ℝ} {b μ₀ V : ℝ}
    (hs : ∀ᵐ x ∂μ, 0 ≤ h x) (hm : ∀ᵐ x ∂μ, μ₀ * m x ≤ b ^ 2)
    (ih : Integrable h μ) (iw : Integrable (fun x => h x * m x) μ)
    (flux : (∫ x, h x ∂μ) = 2 * V) :
    μ₀ * (∫ x, h x * m x ∂μ) ≤ 2 * V * b ^ 2 := by
  sorry

theorem paper_volume_bound [IsFiniteMeasure μ] {z : X → ℂ} (hv : 0 < μ.real Set.univ)
    (i : Integrable (fun x => ‖z x‖) μ)
    (i2 : Integrable (fun x => ‖z x‖ ^ 2) μ)
    (_field : Integrable z μ) :
    ‖∫ x, z x ∂μ‖ ^ 2 ≤ μ.real Set.univ * (∫ x, ‖z x‖ ^ 2 ∂μ) := by
  sorry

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
  sorry

theorem paper_moments (s : Measured v wall lo hi) :
    lo * M v wall ≤ Mh v wall ∧ Mh v wall ≤ hi * M v wall ∧
    lo * (∫ x, electric wall x ∂wall.surface) ≤ Eh wall ∧ 0 ≤ Eh wall := by
  sorry

theorem paper_radial_data (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (_trace : 0 < M v wall) :
    ∃ d : Radial η k lo hi, d.U = stored v ∧ d.M = M v wall ∧ d.Mh = Mh v wall ∧
      d.Eh = Eh wall ∧ d.J = interfaceStress layer ∧ d.grad = (∫ x, grading v x ∂v.vol) ∧
      d.G = Wall.geometric η k (stored v) (M v wall) := by
  sorry

theorem paper_quantum {t er R : ℝ} (hη : 0 < η) (hk : 0 < k) (s : Measured v wall lo hi)
    (r : Regular v wall layer ends) (jac : ∀ᵐ x ∂v.vol, v.jac x = radialJacobian)
    (hj : interfaceStress layer = 0) (hg : ∀ᵐ x ∂v.vol, v.g x = 0)
    (ht : 0 < t) (her : 0 < er) (hr : hi ≤ R) :
    0 < M v wall ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * hi / 2 /
      (1 + lo * er / (2*t) * Wall.participation t er (stored v)
        (∫ x, electric wall x ∂wall.surface)) ∧
    Wall.geometric η k (stored v) (M v wall) ≤ η * k * R / 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem paper_sphere (hη : 0 < η) (hk : 0 < k) (hU : 0 < U) (hM : 0 < M)
    (ht : 0 < t) (her : 0 < er) (radial : R * M - R * E = 4 * U) :
    η * k * R / (2 * geometric η k U M) -
      R * er / (2 * t) * participation t er U E = 1 ∧
    (E = 0 → geometric η k U M = η * k * R / 2) := by
  sorry

theorem paper_form_product {z V Ez Hz : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hU : 0 < U) (hM : 0 < M) (hV : 0 < V)
    (hcs : z ^ 2 ≤ V * Ez) (hm : Mh ≤ hi * M) (he : 0 ≤ Eh)
    (hh : 0 ≤ Hz) (hr : hi ≤ R) (cyl : Mh - Eh = 2 * (Ez + Hz)) :
    z ^ 2 / (V * (2 * U)) * geometric η k U M ≤ η * k * hi / 2 ∧
    η * k * hi / 2 ≤ η * k * R / 2 := by
  sorry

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
  sorry

theorem paper_peak_bound {a L V μ ε c σ P Z Hz b A W : ℝ}
    (hV : 0 < V) (hμ : 0 < μ) (hc : 0 < c)
    (hA : 0 < A) (hσ : 0 < σ) (vacuum : μ * ε * c ^ 2 = 1)
    (bore : 2 / σ * ε * Real.pi * a ^ 2 * L * A ^ 2 * P ≤ Z)
    (peak : μ * Mh ≤ 2 * V * b ^ 2) (hz : 0 ≤ Hz)
    (cyl : Mh - ε * W = 2 * (Z + Hz)) :
    2 / (σ * c ^ 2) * (Real.pi * a ^ 2 * L / V) * P +
      1 / c ^ 2 * (W / (2 * V * A ^ 2)) ≤ b ^ 2 / A ^ 2 := by
  sorry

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
  sorry

theorem paper_square_shape :
    shapeFactor squareMean squareField = 64 / π ^ 4 := by
  sorry

variable {J₀ J₁ : ℝ → ℝ}

theorem paper_cylinder_shape (h : BesselData J₀ J₁) {j : ℝ}
    (hj : 0 < j) (hj₀ : J₀ j = 0) (hj₁ : J₁ j ≠ 0) :
    shapeFactor diskMean (fun r => J₀ (j * r)) = 4 / j ^ 2 := by
  sorry

theorem paper_cg_relative_ratio
    {C G η k s U W N Z A : ℝ}
    (hη : 0 < η) (hk : 0 < k) (hs : 0 < s) (hU : 0 < U)
    (hwall : s * (W - N) = 2 * (Z + A))
    (hN : N = 0) (hA : A = 0) (hZ : Z = 2 * U)
    (hG : G * W = 2 * η * k * U) :
    C * G / (η * k * s / 2) = C := by
  sorry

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
  sorry

theorem paper_moment_minimum (K : Submodule ℝ F)
    (hw : ∀ k ∈ K, ⟪s.w, k⟫ = 0) :
    IsLeast (trialEnergies s.w K) (s.moment * (s.c ^ 2 * s.V)) := by
  sorry

variable (d : HodgeData s.w)

theorem paper_moment_deficit :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) -
      ‖d.grad‖ ^ 2 / (s.c ^ 2 * s.V) - ‖d.harm‖ ^ 2 / (s.c ^ 2 * s.V) := by
  sorry

theorem paper_moment_le : s.moment ≤ d.Izz / (4 * s.c ^ 2 * s.V) := by
  sorry

theorem paper_moment_eq_ceiling_iff_revolution (Revolves : Prop)
    (hrev : d.grad = 0 ↔ Revolves) :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) ↔
      Revolves ∧ ∀ m ∈ d.M, ⟪d.H₀, m⟫ = 0 := by
  sorry

theorem paper_lowest_mode_bound (hbright : 0 < s.formFactor 0) :
    0 < 4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ∧
    4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ≤ s.ω 0 ^ 2 := by
  sorry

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
  sorry

theorem paper_positive_multiplet (b : OrthonormalBasis ι ℂ E)
    {V : ℝ} (hV : 0 < V) (z : E)
    (hpos : 0 < ∑ i, formFactor V (b i) z) :
    ‖bright z‖ = 1 ∧
    formFactor V (bright z) z = ∑ i, formFactor V (b i) z ∧
    ∀ x : E, ‖x‖ = 1 →
      formFactor V x z = ∑ i, formFactor V (b i) z →
      ∃ a : ℂ, ‖a‖ = 1 ∧ x = a • bright z := by
  sorry

end Finite

theorem paper_degenerate_block_bound
    (C ω : ℕ → ℝ) (s : Finset ℕ) {c V Izz ω₀ M : ℝ}
    (hc : 0 < c) (hV : 0 < V) (hI : 0 < Izz)
    (hC : ∀ n, 0 ≤ C n) (hω : ∀ n, 0 < ω n)
    (hdeg : ∀ n ∈ s, ω n = ω₀)
    (hsum : HasSum (fun n => C n / ω n ^ 2) M)
    (hceil : M ≤ Izz / (4 * c ^ 2 * V)) :
    4 * c ^ 2 * V / Izz * (∑ n ∈ s, C n) ≤ ω₀ ^ 2 := by
  sorry

section Spectral

theorem paper_hasSum_formFactor (b : HilbertBasis ℕ ℂ E)
    (z : E) {V : ℝ} (hV : 0 < V) (hz : ‖z‖ ^ 2 = V) :
    HasSum (fun n => formFactor V (b n) z) 1 := by
  sorry

theorem paper_hasSum_inverse_moment
    {W : Type*} [NormedAddCommGroup W]
    (b : HilbertBasis ℕ ℂ E) (z u : E) (w : W) (ω : ℕ → ℝ)
    {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (hω : ∀ n, 0 < ω n)
    (hcoeff : ∀ n, ⟪b n, u⟫ = ⟪b n, z⟫ / (((ω n / c) ^ 2 : ℝ) : ℂ))
    (henergy : (⟪z, u⟫).re = ‖w‖ ^ 2) :
    HasSum (fun n => formFactor V (b n) z / ω n ^ 2)
      (‖w‖ ^ 2 / (c ^ 2 * V)) := by
  sorry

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
  sorry

theorem paper_cylinder {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = s.V * R^2 / 2) :
    s.moment = R^2 / (8 * s.c ^ 2) := by
  sorry

theorem paper_sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (inertia : d.Izz = 2 * s.V * R^2 / 5) :
    s.moment = R^2 / (10 * s.c ^ 2) := by
  sorry

theorem paper_prism {L area torsion : ℝ} (hl : 0 < L) (ha : 0 < area)
    (volume : s.V = L * area) (hm : d.M = ⊥)
    (warping : ‖d.H₀ - d.grad‖ ^ 2 = L * torsion / 4) :
    s.moment = torsion / (4 * s.c ^ 2 * area) := by
  sorry

theorem paper_projection_formula (v : F) (hv : v ∈ d.M)
    (hs : ∀ y ∈ d.M, ∃ t : ℝ, y = t • v) (hn : v ≠ 0) :
    ‖d.harm‖ ^ 2 = ⟪d.H₀, v⟫ ^ 2 / ‖v‖ ^ 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Cavity.Annulus
end

/-! ## Inertia -/

section

namespace Cavity.Inertia
open Real

theorem paper_circular (L R : ℝ) :
    2 * π * L * (∫ r in (0:ℝ)..R, r) = π * L * R^2 ∧
    2 * π * L * (∫ r in (0:ℝ)..R, r^3) = π * L * R^4 / 2 := by
  sorry

theorem paper_sections (R : ℝ) :
    π * (∫ z in -R..R, R^2 - z^2) = 4 * π * R^3 / 3 ∧
    π/2 * (∫ z in -R..R, (R^2 - z^2)^2) = 8 * π * R^5 / 15 := by
  sorry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (s : Axion.Spectrum E F) (d : Axion.HodgeData s.w)

theorem paper_cylinder {L R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = 2 * π * L * ∫ r in (0:ℝ)..R, r)
    (moment : d.Izz = 2 * π * L * ∫ r in (0:ℝ)..R, r^3) :
    s.moment = R^2/(8*s.c^2) := by
  sorry

theorem paper_sphere {R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (vol : s.V = π * (∫ z in -R..R, R^2 - z^2))
    (moment : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2)) :
    s.moment = R^2/(10*s.c^2) := by
  sorry

theorem paper_concentric_shell {a R : ℝ} (hg : d.grad = 0) (hm : d.M = ⊥)
    (volume : s.V = π * (∫ z in -R..R, R^2 - z^2) - π * (∫ z in -a..a, a^2 - z^2))
    (inertia : d.Izz = π/2 * (∫ z in -R..R, (R^2 - z^2)^2) -
      π/2 * (∫ z in -a..a, (a^2 - z^2)^2)) :
    s.moment = (R^5-a^5)/(10*s.c^2*(R^3-a^3)) := by
  sorry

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
  sorry

theorem paper_reciprocity (hA : IsWeakSolution μ C J A) (hμ : 0 < μ)
    (hB : IsWeakSolution μ C F B) :
    ⟪J, B⟫ = ⟪F, A⟫ := by
  sorry

end IsWeakSolution
namespace CurlExtension
variable (E : CurlExtension C D)
variable {j a : V} {J A : W}

theorem paper_monotonicity (hμ : 0 < μ) (hp : E.PreservesPairing j J)
    (ha : IsWeakSolution μ C j a) (hA : IsWeakSolution μ D J A) :
    ⟪j, a⟫ ≤ ⟪J, A⟫ := by
  sorry

variable {cutoff : W →ₗ[ℝ] V}
variable {j₁ j₂ a₁ a₂ : V} {J₁ J₂ A₁ A₂ : W}

theorem paper_extend_difference
    (ha₁ : IsWeakSolution μ C j₁ a₁) (ha₂ : IsWeakSolution μ C j₂ a₂)
    (hp₁ : E.PreservesPairing j₁ J₁) (hp₂ : E.PreservesPairing j₂ J₂)
    (hloc : E.Localized cutoff (a₁ - a₂) (J₁ - J₂)) :
    IsWeakSolution μ D (J₁ - J₂) (E.extend (a₁ - a₂)) := by
  sorry

theorem paper_radius_independence {R : ℝ} (hμ : 0 < μ)
    (j a : Set.Ioo (0 : ℝ) R → V) (J A : Set.Ioo (0 : ℝ) R → W)
    (ha : ∀ r, IsWeakSolution μ C (j r) (a r))
    (hA : ∀ r, IsWeakSolution μ D (J r) (A r))
    (hp : ∀ r, E.PreservesPairing (j r) (J r))
    (hloc : ∀ r s : Set.Ioo (0 : ℝ) R, r < s →
      ∃ P : W →ₗ[ℝ] V, E.Localized P (a r - a s) (J r - J s))
    (r s : Set.Ioo (0 : ℝ) R) :
    ⟪J r, A r⟫ - ⟪j r, a r⟫ = ⟪J s, A s⟫ - ⟪j s, a s⟫ := by
  sorry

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
  sorry

theorem paper_dipole_matching (μ b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    dipIn μ b ρ b = dipOut μ ρ b ∧
    deriv (dipIn μ b ρ) b = deriv (dipOut μ ρ) b := by
  sorry

theorem paper_exterior_agreement (μ b₁ b₂ ρ r θ : ℝ)
    (hb₁ : 0 < b₁) (h₁₂ : b₁ < b₂) (hb₂ρ : b₂ < ρ) (hr : b₂ ≤ r) :
    monopole μ b₁ ρ r = monopole μ b₂ ρ r ∧
    dipole μ b₁ ρ r = dipole μ b₂ ρ r ∧
    dipoleZ μ b₁ ρ r θ = dipoleZ μ b₂ ρ r θ := by
  sorry

theorem paper_wall_zero (μ b ρ θ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    monopole μ b ρ ρ = 0 ∧ dipole μ b ρ ρ = 0 ∧ dipoleZ μ b ρ ρ θ = 0 := by
  sorry

theorem paper_monoIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (_radius : 0 < ρ) :
    negRadial 0 (monoIn μ b ρ) r = μ / (π * b ^ 2) := by
  sorry

theorem paper_monoOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 0 (monoOut μ ρ) r = 0 := by
  sorry

theorem paper_dipIn_poisson (μ b ρ r : ℝ) (hb : 0 < b) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipIn μ b ρ) r = μ * (4 * r / (π * b ^ 4)) := by
  sorry

theorem paper_dipOut_poisson (μ ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    negRadial 1 (dipOut μ ρ) r = 0 := by
  sorry

theorem paper_monopole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (_hbρ : b < ρ) :
    (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * monopole μ b ρ r) =
      μ * L / (2 * π) * (Real.log (ρ / b) + 1 / 4) := by
  sorry

theorem paper_dipole_pairing (μ L b ρ : ℝ) (hb : 0 < b) (hbρ : b < ρ) :
    (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * dipole μ b ρ r) =
      μ * L / (2 * π) * (4 / (3 * b ^ 2) - 1 / ρ ^ 2) := by
  sorry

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
  sorry

theorem paper_shunt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (e : HilbertBasis ℕ ℝ E) (j a : E)
    (μ ε c : ℝ) (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n)
    (_hc : 0 < c) (hε : 0 < ε) (vac : μ * ε * c ^ 2 = 1)
    (coeff : ∀ n, ⟪e n,a⟫ = μ * ⟪e n,j⟫ / (ω n / c) ^ 2) :
    HasSum (fun n => (2 / (ε * ω n) * ⟪j,e n⟫ ^ 2) / ω n) (2 * ⟪j,a⟫) := by
  sorry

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
  sorry

theorem paper_monopole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (2 * L / b ^ 2) * (∫ r in (0 : ℝ)..b, r * PipeEnergy.monopole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * log (R/a) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  sorry

theorem paper_dipole {b R L : ℝ} (hb : b ∈ Ioo 0 a) (ha : a ≤ R)
    (smallPair : ⟪p.j b,p.small b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b a r))
    (largePair : ⟪p.largeJ b,p.large b⟫ =
      (4 * L / b ^ 4) * (∫ r in (0 : ℝ)..b, r ^ 2 * PipeEnergy.dipole μ b R r)) :
    0 ≤ p.excess b ∧ p.excess b ≤ μ * L / (2 * π) * (1 / a ^ 2 - 1 / R ^ 2) ∧
    Tendsto p.excess (𝓝[>] 0) (𝓝 (p.excess b)) := by
  sorry

theorem paper_spectral_limit (cell pipe : ℝ → ℕ → ℝ)
    (hc : ∀ b ∈ Ioo 0 a, HasSum (cell b) (2 * ⟪p.J b,p.cell b⟫))
    (hp : ∀ b ∈ Ioo 0 a, HasSum (pipe b) (2 * ⟪p.j b,p.small b⟫))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    Tendsto (fun b => (∑' n, (cell b n - pipe b n)) / 2) (𝓝[>] 0) (𝓝 (p.excess r)) := by
  sorry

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
  sorry

theorem paper_D_nonneg (hm : 0 ≤ s.M)
    (_trace : 0 < s.M) : 0 ≤ s.D := by
  sorry

theorem paper_D_pos (hm : 0 < s.M) (hh : 0 < hmin) : 0 < s.D := by
  sorry

theorem paper_enclosure (hd : 0 < s.D) :
    η * k * hmin / 2 / s.D ≤ s.G ∧ s.G ≤ η * k * hmax / 2 / s.D := by
  sorry

theorem paper_core_necessary (hflat : s.grad = 0) (hg : η * k * hmax / 2 < s.G) :
    s.Eh < s.J ∧ 0 < s.J := by
  sorry

theorem paper_strict_liner (hflat : s.grad = 0) (hj : s.J < 0) :
    s.G ≤ η * k * hmax / 2 / s.D ∧ η * k * hmax / 2 / s.D < η * k * hmax / 2 := by
  sorry

theorem paper_sidewall (hm : 0 < s.M) {Mcap Gtotal : ℝ} (hc : 0 ≤ Mcap)
    (ht : Gtotal = 2 * η * k * s.U / (s.M + Mcap)) : Gtotal ≤ s.G := by
  sorry

theorem paper_graded {α : ℝ} (ha : α ∈ Set.Ico (0 : ℝ) 2)
    (hj : s.J = 0) (hgrad : -2 * α * s.U ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 / (1 - α / 2) := by
  sorry

theorem paper_graded_zero (hj : s.J = 0) (hgrad : 0 ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 := by
  sorry

end Radial
namespace Layers
variable {s : Radial η k hmin hmax} (L : Layers s)

theorem paper_liner_sign (hl : L.ein ≤ L.eout) : s.J ≤ 0 := by
  sorry

theorem paper_core_sign (hc : L.eout ≤ L.ein)
    (_trace : 0 < s.M) : 0 ≤ s.J := by
  sorry

theorem paper_liner_strict_iff (hl : L.ein < L.eout) : s.J < 0 ↔ 0 < L.A := by
  sorry

theorem paper_liner_D (hl : L.ein ≤ L.eout) :
    s.D = 1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U) := by
  sorry

theorem paper_liner (hl : L.ein ≤ L.eout) :
    0 < s.M ∧
    s.G ≤ η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ∧
    η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ≤
      η * k * hmax / 2 := by
  sorry

theorem paper_outer (hl : L.ein ≤ L.eout) {Rout : ℝ} (hr : hmax ≤ Rout) :
    s.G ≤ η * k * Rout / 2 := by
  sorry

theorem paper_loss_floor (hl : L.ein ≤ L.eout) {Rs tanδ p : ℝ}
    (hr : 0 < Rs) (ht : 0 < tanδ) (hp : 0 ≤ p) :
    2 * Rs / (η * k * hmax) ≤ p * tanδ + 2 * Rs / (η * k * hmax) ∧
    p * tanδ + 2 * Rs / (η * k * hmax) ≤ p * tanδ + Rs / s.G := by
  sorry

end Layers

theorem paper_growth {ι : Type*} {l : Filter ι} {freq lo hi : ι → ℝ} {c : ℝ}
    (m : ∀ i, Radial η (freq i) (lo i) (hi i))
    (hη : 0 < η) (hc : 0 < c) (hk : ∀ i, c ≤ freq i * lo i)
    (hm : ∀ i, 0 < (m i).M) (hd : Tendsto (fun i => (m i).D) l (𝓝 0)) :
    Tendsto (fun i => (m i).G) l atTop := by
  sorry

section Spectrum
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Rs tanδ : ℝ} {p : V → ℝ} {T : V →ₗ[ℂ] V}

theorem paper_LinerModes_rayleigh_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) (x : V) (hx : ‖x‖ = 1) :
    (inner ℂ x (T x)).im = 0 ∧
    p x * tanδ + 2 * Rs / (η * k * hmax) ≤ (inner ℂ x (T x)).re := by
  sorry

theorem paper_LinerModes_eigenvalue_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) {z : ℂ} (hz : Module.End.HasEigenvalue T z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ T x = z • x ∧
      p x * tanδ + 2 * Rs / (η * k * hmax) ≤ z.re := by
  sorry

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
  sorry

theorem paper_radial_equation {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (slope k) (-(k^2 - 2 / r^2) * profile k r) r := by
  sorry

theorem paper_regular_center (k : ℝ) : profile k 0 = 0 ∧
    Tendsto (profile k) (𝓝 0) (𝓝 0) := by
  sorry

theorem paper_matching :
    -profile (2*π) 1 = 1 ∧ profile π 1 = 1 ∧
    -slope (2*π) 1 = slope π 1 := by
  sorry

theorem paper_outer_zero : ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 := by
  sorry

theorem paper_trace_integral :
    (2 * π) * (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ) = 8 * π / 3 := by
  sorry

theorem paper_exceeds {R η U M : ℝ} (hη : 0 < η) (hm : 0 < M)
    (radial : R * M + (4 - 1) * ((2 * π) *
      (∫ θ in (0:ℝ)..π, (profile π 1 * sin θ) ^ 2 * sin θ)) = 4 * U) :
    η * π * R / 2 < 2 * η * π * U / M := by
  sorry

theorem paper_matched_radius :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      -profile (2*π) 1 = profile π 1 ∧ -slope (2*π) 1 = slope π 1 ∧
      ∀ η U M : ℝ, 0 < η → 0 < M → R * M + 8 * π = 4 * U →
        0 < U ∧ η * π * R / 2 < 2 * η * π * U / M := by
  sorry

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
  sorry

theorem paper_primitive_boundary {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    primitive k r = r * (slope k r ^ 2 + (k^2 - 2/r^2) * profile k r ^ 2)
      - profile k r * slope k r := by
  sorry

theorem paper_radial_integral {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * k ^ 2 * (∫ r in a..b, profile k r ^ 2) = primitive k b - primitive k a := by
  sorry

theorem paper_interface :
    primitive (2*π) 1 - primitive π 1 = 3 * π ^ 2 := by
  sorry

theorem paper_boundary_positive {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    0 < wallEnergy R := by
  sorry

theorem paper_radial_balance {R : ℝ} (hr : 1 < R) (hz : profile π R = 0) :
    R * wallEnergy R + 8 * π = 4 * bulkEnergy R := by
  sorry

theorem paper_improvement :
    ∃ R, 1 < R ∧ R < 2 ∧ profile π R = 0 ∧
      0 < wallEnergy R ∧ 0 < bulkEnergy R ∧
      R * wallEnergy R + 8 * π = 4 * bulkEnergy R ∧
      ∀ η : ℝ, 0 < η → η * π * R / 2 < 2 * η * π * bulkEnergy R / wallEnergy R := by
  sorry

end
end Cavity.CoreSphere
end

