-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Cylinder
public import Cavity.Proofs.Radial
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Axisymmetric vacuum Maxwell equations with the common axial phase
removed. The other polarization follows on replacing E by ηH and ηH
by -E. No division by the transverse wavenumber is needed. -/
namespace Cavity.Monopole
open Radial Set
noncomputable section

theorem complex_solution {d a : ℝ} (e w : ℝ → ℂ)
    (he : ContinuousOn e (Icc 0 a)) (hw : ContinuousOn w (Icc 0 a))
    (de : ∀ r ∈ Ioo 0 a, HasDerivAt e ((d:ℂ) * w r) r)
    (dw : ∀ r ∈ Ioo 0 a, HasDerivAt (fun x : ℝ => (x:ℂ) * w x) ((r:ℂ) * e r) r)
    (hn : ∀ r ∈ Icc 0 a, u d r ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) (hp : 0 < r) :
    e r = e 0 * u d r ∧ w r = e 0 * v d r := by
  have h (P : ℂ →L[ℝ] ℝ) :
      P (e r) = P (e 0) * u d r ∧ P (w r) = P (e 0) * v d r := by
    have pe (x : ℝ) (hx : x ∈ Ioo 0 a) :
        HasDerivAt (fun y => P (e y)) (d * P (w x)) x := by
      simpa only [Function.comp_def, ← Complex.real_smul, map_smul, smul_eq_mul] using
        P.hasFDerivAt.comp_hasDerivAt x (de x hx)
    have pw (x : ℝ) (hx : x ∈ Ioo 0 a) :
        HasDerivAt (fun y => y * P (w y)) (x * P (e x)) x := by
      simpa only [Function.comp_def, ← Complex.real_smul, map_smul, smul_eq_mul] using
        P.hasFDerivAt.comp_hasDerivAt x (dw x hx)
    have hq := regular_solution (P ∘ e) (P ∘ w) (P.continuous.comp_continuousOn he)
      (P.continuous.comp_continuousOn hw) pe pw hn hr
    exact ⟨hq.1,hq.2 hp⟩
  have h₁ := h Complex.reCLM
  have h₂ := h Complex.imCLM
  constructor <;> apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,zero_add]
  · exact h₁.1
  · exact h₂.1
  · exact h₁.2
  · exact h₂.2

theorem positive {d : ℝ} (hd : 0 ≤ d) (r : ℝ) : u d r ≠ 0 := by
  have ht : 0 ≤ t d r := by unfold t; positivity
  have h := PipeWeight.long_lower ht
  unfold PipeWeight.long at h
  unfold u
  intro he
  rw [he] at h
  nlinarith [mul_nonneg ht (sq_nonneg (Series.family 1 (t d r)))]

namespace Sector
variable {a k z : ℝ} (s : Sector a k z)

theorem reduction (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = -(Complex.I * z) * s.magnetic r ∧
    s.hp r = -(Complex.I * k) * s.magnetic r ∧
    HasDerivAt s.ez (((z^2-k^2:ℝ):ℂ) * s.magnetic r) r ∧
    HasDerivAt (fun x : ℝ => (x:ℂ) * s.magnetic x) ((r:ℂ) * s.ez r) r := by
  have nk : -(Complex.I * (k:ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk.ne'))
  have hh : s.hp r = -(Complex.I * k) * s.magnetic r := by
    rw [magnetic, mul_div_cancel₀ _ nk]
  have he : s.er r = -(Complex.I * z) * s.magnetic r := by
    apply mul_left_cancel₀ nk
    rw [← s.ampere_r r hr, hh]
    ring
  refine ⟨he,hh,?_,?_⟩
  · have h := s.faraday_p r hr
    rw [he,hh] at h
    convert h using 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp only [magnetic, ← mul_div_assoc]
    convert (s.ampere_z r hr).div_const (-(Complex.I * (k:ℂ))) using 1
    rw [eq_div_iff nk]
    ring

theorem profiles (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    s.ez r = s.ez 0 * u (z^2-k^2) r ∧
    s.er r = -(Complex.I * z) * (s.ez 0 * v (z^2-k^2) r) ∧
    s.hp r = -(Complex.I * k) * (s.ez 0 * v (z^2-k^2) r) := by
  have sub : Icc 0 r ⊆ Ico 0 a := fun _ hx => ⟨hx.1,hx.2.trans_lt hr.2⟩
  have hw : ContinuousOn s.magnetic (Icc 0 r) := (s.ch.mono sub).div_const _
  have hs (x) (hx : x ∈ Ioo 0 r) := s.reduction hk (r := x) ⟨hx.1,hx.2.trans hr.2⟩
  obtain ⟨he,hm⟩ := complex_solution s.ez s.magnetic (s.ce.mono sub) hw
    (fun x hx => (hs x hx).2.2.1) (fun x hx => (hs x hx).2.2.2)
    hn (right_mem_Icc.mpr hr.1.le) hr.1
  rw [← hm]
  exact ⟨he,(s.reduction hk hr).1,(s.reduction hk hr).2.1⟩

theorem norms (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    ‖s.ez r‖^2 = ‖s.ez 0‖^2 * u (z^2-k^2) r ^ 2 ∧
    ‖s.er r‖^2 = z^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 ∧
    ‖s.hp r‖^2 = k^2 * ‖s.ez 0‖^2 * v (z^2-k^2) r ^ 2 := by
  obtain ⟨he,hr',hh⟩ := s.profiles hk hr hn
  simp [he, hr', hh, Real.norm_eq_abs, mul_pow, mul_assoc]

end Sector

open Torus MeasureTheory

theorem weight {a k z ψ : ℝ} {n : ℤ} {e : Cylinder.Field} {tm te : Sector a k z}
    (hk : 0 < k) (rep : Projects ψ n e tm te) {r : ℝ} (hr : r ∈ Ioo 0 a)
    (hn : ∀ x ∈ Icc 0 r, u (z^2-k^2) x ≠ 0) :
    density ψ e (0,n) r * r =
      ‖tm.ez 0‖^2 * (r * u (z^2-k^2) r ^ 2) +
      (z^2 * ‖tm.ez 0‖^2 + k^2 * ‖te.ez 0‖^2) * (r * v (z^2-k^2) r ^ 2) := by
  obtain ⟨h₁,h₂,h₃⟩ := rep r hr
  obtain ⟨hz,hr',_⟩ := tm.norms hk hr hn
  rw [density,Fin.sum_univ_three,h₁,h₂,h₃,norm_neg,hz,hr',(te.norms hk hr hn).2.2]
  ring

theorem energy_split {ε L a k z ψ : ℝ} {n : ℤ} {e : Cylinder.Field}
    {tm te : Sector a k z} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (rep : Projects ψ n e tm te)
    (hn : ∀ x ∈ Ico 0 a, u (z^2-k^2) x ≠ 0) :
    let d := z^2-k^2
    modes (Cylinder.radial ε L a) ψ e (0,n) =
      ε * Real.pi * L / 2 *
      (‖tm.ez 0‖^2 * (∫ r in (0:ℝ)..a, r * u d r ^ 2) +
       (z^2 * ‖tm.ez 0‖^2 + k^2 * ‖te.ez 0‖^2) * ∫ r in (0:ℝ)..a, r * v d r ^ 2) := by
  intro d
  rw [modes,Cylinder.integral_radial he hl ha]
  congr 1
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro r hr
    exact weight hk rep hr (fun x hx => hn x ⟨hx.1,hx.2.trans_lt hr.2⟩)
  · exact (continuous_const.mul (continuous_id.mul ((cu d).pow 2))).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_id.mul ((cv d).pow 2))).intervalIntegrable _ _

theorem synchronous {ε L a k β ψ : ℝ} {n : ℤ} {e : Cylinder.Field}
    {tm te : Sector a k (k/β)} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < β) (hle : β ≤ 1) (rep : Projects ψ n e tm te) :
    modes (Cylinder.radial ε L a) ψ e (0,n) =
      ε * Real.pi * a^2 * L / 4 *
        (‖tm.ez 0‖^2 * Series.eFactor (k*a) (argument (k*a) β) +
         ‖te.ez 0‖^2 * Series.hFactor (k*a) (argument (k*a) β)) := by
  have ht : 0 ≤ (k/β)^2 - k^2 := by
    have h : k ≤ k/β := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hk.le hle)
    nlinarith
  rw [energy_split he hl ha hk rep (fun x _ => positive ht x)]
  obtain ⟨hu,hv⟩ := energy_factors (k := k) (a := a) hb hle
  linear_combination (ε * Real.pi * L / 4 * ‖tm.ez 0‖^2) * hu +
    (ε * Real.pi * L / 4 * ‖te.ez 0‖^2) * hv

/-- Impedance bounds with no modal energy or pairing premise. The
zero-exterior implication in the last conclusion is the continuation
input for an empty conducting cavity. -/
theorem acceleration {ε L a k η ω β ψ : ℝ} {n : ℤ} (standing : Bool)
    (e h : Cylinder.Field) (tm te : Sector a k (k/β)) (ue uh : ℝ)
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hη : 0 < η)
    (hω : 0 < ω) (hb : 0 < β) (hle : β ≤ 1)
    (vac : ε * η * ω = k) (sync : axial ψ L (0,n) = k/β)
    (ef : Torus.finite (Cylinder.radial ε L a) e) (hf : Torus.finite (Cylinder.radial ε L a) h)
    (hu : 0 ≤ ue) (hv : 0 ≤ uh)
    (eq : energy (Cylinder.radial ε L a) e + ue = energy (Cylinder.radial ε L a) h + uh)
    (pos : 0 < energy (Cylinder.radial ε L a) e + ue)
    (hs : standing = true → Cylinder.Standing (Cylinder.radial ε L a) ψ e h)
    (rep : Projects ψ n e tm te) :
    let U := (energy (Cylinder.radial ε L a) e + ue) + (energy (Cylinder.radial ε L a) h + uh)
    let V := (L:ℂ) * tm.ez 0
    let RQ := ‖V‖^2 / (ω * U)
    let Φ := Series.eFactor (k*a) (argument (k*a) β)
    let upper := wave standing * (η * (k*L)) / (Real.pi * (k*a)^2 * Φ)
    RQ ≤ upper ∧ RQ / L ≤ wave standing * (η*k) / (Real.pi * (k*a)^2 * Φ) ∧
    (V ≠ 0 → (ue = 0 → V = 0) → RQ < upper) := by
  let ρ := Cylinder.radial ε L a
  let electric : Spectrum := ⟨_,nonneg ρ ψ e,_,integrated ρ ψ e ef,ue,hu⟩
  let magnetic : Spectrum := ⟨_,nonneg ρ ψ h,_,integrated ρ ψ h hf,uh,hv⟩
  let m : Cell := ⟨electric,magnetic,ω,hω,congrArg (ω * ·) eq.symm⟩
  have hU : 0 < m.energy := add_pos pos (eq ▸ pos : 0 < energy ρ h + uh)
  have hp : standing = true → HasPartner m.electric (0,n) := by
    intro hsw
    obtain ⟨anti,hψ,h₁,_⟩ := Cylinder.backward hl (hs hsw)
    refine ⟨partner anti (0,n),pair_distinct _ _ L ?_,h₁ _⟩
    rw [← hψ,sync]
    positivity
  have hx : 0 ≤ argument (k*a) β := by unfold argument; positivity
  obtain ⟨he',hh'⟩ := Series.modified.phi_pos (mul_pos hk ha) hx
  rw [← Series.eq_e] at he'
  rw [← Series.eq_h] at hh'
  let X := ε * Real.pi * a^2 * L / 4 * ‖te.ez 0‖^2 * Series.hFactor (k*a) (argument (k*a) β)
  have ht : 0 ≤ X := by unfold X; positivity
  have mode := synchronous he hl ha hk hb hle rep
  let data : Acceleration m := ⟨n,standing,hp,L,a,k,ε,η,hl,ha,hk,he,hη,vac,hU,tm.ez 0,
    _,he',X,ht,mode.trans (by unfold X; ring)⟩
  exact ⟨data.bound,data.length_bound,data.strict⟩

end
end Cavity.Monopole
