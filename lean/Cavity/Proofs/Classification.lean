-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Mode
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! The synchronous dipole in cylindrical coordinates. The axial factor is
removed, H includes the vacuum impedance, and K is the imaginary axial
wavenumber. The factors of er, ep, ez are cos, sin, cos, respectively.
The factors of hr, hp, hz are sin, cos, sin. -/

namespace Cavity.Classification
open Set

theorem constant {f : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn f (Icc 0 a))
    (hd : ∀ r ∈ Ioo 0 a, HasDerivAt f 0 r) {r : ℝ} (hr : r ∈ Icc 0 a) :
    f r = f 0 := by
  rcases hr.1.eq_or_lt with h|h
  · rw [h]
  have ha := h.trans_le hr.2
  obtain ⟨b,hb⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  have hi : EqOn f (fun _ => b) (Ioo 0 a) := fun x hx => hb x hx
  have he := hi.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo ha.ne])
  exact (he hr).trans (he (left_mem_Icc.mpr ha.le)).symm

namespace System
variable {a : ℝ} {K : ℂ} (s : System a K)

/-- The potentially singular longitudinal branch is zero at every radius. -/
theorem longitudinal_sum {r : ℝ} (hr : r ∈ Ioo 0 a) : s.ez r + s.hz r = 0 := by
  have hc : ContinuousOn (fun x : ℝ => (x:ℂ) * (s.ez x + s.hz x)) (Icc 0 a) :=
    Complex.continuous_ofReal.continuousOn.mul (s.cez.add s.chz)
  have h := constant hc (fun x hx => by
    have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    convert (hasDerivAt_id' x).ofReal_comp.mul
      ((s.faraday_p x hx).add (s.ampere_p x hx)) using 1
    push_cast
    simp only [Pi.add_apply]
    have he := s.faraday_r x hx
    have hh := s.ampere_r x hx
    field_simp at he hh
    linear_combination he - hh) (Ioo_subset_Icc_self hr)
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  simpa [nr] using h

theorem transverse_balance (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r + s.ep r = s.hp r - s.hr r := by
  apply mul_left_cancel₀ hk
  have hz := s.longitudinal_sum hr
  have ht : -s.ez r / (r:ℂ) = s.hz r / (r:ℂ) := by rw [show -s.ez r = s.hz r by linear_combination -hz]
  linear_combination -(s.faraday_r r hr) + s.ampere_r r hr + ht

theorem differences (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 a) :
    s.er r - s.hp r = s.er 0 - s.hp 0 ∧ s.er r - s.ep r = 2 * s.er 0 := by
  constructor
  · apply constant (s.cer.sub s.chp) _ hr
    intro x hx
    convert (s.div_e x hx).sub (s.ampere_z x hx) using 1
    rw [s.transverse_balance hk hx]
    ring
  · rw [show 2 * s.er 0 = s.er 0 - s.ep 0 by rw [s.axis]; ring]
    apply constant (s.cer.sub s.cep) _ hr
    intro x hx
    convert (s.div_e x hx).sub (s.faraday_z x hx) using 1
    rw [add_comm (s.ep x)]
    linear_combination K * s.longitudinal_sum hx

theorem longitudinal (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.ez r = K * (s.er 0 - s.hp 0) * r ∧ s.hz r = -K * (s.er 0 - s.hp 0) * r := by
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have h := s.ampere_r r hr
  rw [sub_eq_iff_eq_add, div_eq_iff nr] at h
  rw [← (s.differences hk (Ioo_subset_Icc_self hr)).1]
  constructor
  · linear_combination s.longitudinal_sum hr - h
  · linear_combination h

/-- The remaining radial equation has integrating factor r². -/
theorem radial (hk : K ≠ 0) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    s.er r = s.er 0 - K^2 * (s.er 0 - s.hp 0) * (r:ℂ)^2 / 4 := by
  let q := K^2 * (s.er 0 - s.hp 0) / 4
  let F := fun x : ℝ => (x:ℂ)^2 * (s.er x - s.er 0) + q * (x:ℂ)^4
  have hc : ContinuousOn F (Icc 0 a) := by
    have cm : ContinuousOn (fun x : ℝ => (x:ℂ)) (Icc 0 a) :=
      Complex.continuous_ofReal.continuousOn
    exact ((cm.pow 2).mul (s.cer.sub continuousOn_const)).add
      (continuousOn_const.mul (cm.pow 4))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 a) : HasDerivAt F 0 x := by
    have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have d := (hasDerivAt_id' x).ofReal_comp
    convert ((d.pow 2).mul ((s.div_e x hx).sub_const (s.er 0))).add
      ((d.pow 4).const_mul q) using 1
    simp only [Pi.pow_apply, Complex.ofReal_one, Nat.cast_ofNat, s.longitudinal hk hx |>.1]
    have hp := (s.differences hk (Ioo_subset_Icc_self hx)).2
    rw [show s.ep x = s.er x - 2 * s.er 0 by linear_combination -hp]
    unfold q
    field_simp
    ring
  have ht := constant hc hd (Ioo_subset_Icc_self hr)
  simp only [F,q,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),zero_mul,mul_zero,add_zero] at ht
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 nr)
  linear_combination ht

theorem complete {k : ℝ} (hk : k ≠ 0) (p : System a (Complex.I * k))
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    let u := p.er 0
    let v := p.hp 0
    let d := Mode.quad k u v * (r:ℂ)^2
    p.ez r = Complex.I * k * (u-v) * r ∧ p.hz r = -Complex.I * k * (u-v) * r ∧
    p.er r = u + d ∧ p.ep r = -u + d ∧ p.hr r = v - d ∧ p.hp r = v + d := by
  have hn : Complex.I * (k:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  obtain ⟨he,hh⟩ := p.longitudinal hn hr
  obtain ⟨h₁,h₂⟩ := p.differences hn (Ioo_subset_Icc_self hr)
  have h₃ := p.transverse_balance hn hr
  have h₄ := p.radial hn hr
  rw [mul_pow Complex.I, Complex.I_sq] at h₄
  dsimp only [Mode.quad]
  refine ⟨he,by rw [neg_mul Complex.I]; exact hh,?_,?_,?_,?_⟩
  · linear_combination h₄
  · linear_combination h₄ - h₂
  · linear_combination h₃ - h₁ + h₂ - h₄
  · linear_combination h₄ - h₁

end System
end Cavity.Classification
