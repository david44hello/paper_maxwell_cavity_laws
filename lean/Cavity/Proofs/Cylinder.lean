-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Budget
public import Cavity.Proofs.Classification
public import Cavity.Proofs.Torus

@[expose] public section

/-! The radial measure includes the Jacobian, angular and axial volumes,
permittivity and time averaging. Both fields use the same measure when
the magnetic field is scaled by the vacuum impedance. -/
open MeasureTheory Set
namespace Cavity.Cylinder
open Torus Classification
noncomputable section

theorem inside (ε L a : ℝ) : ∀ᵐ r ∂radial ε L a, r ∈ Ioo 0 a := by
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem integral_radial {ε L a : ℝ} (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ r, g r ∂radial ε L a) =
      ε * Real.pi * L / 2 * ∫ r in (0:ℝ)..a, g r * r := by
  rw [radial, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ha.le, ← restrict_Ioo_eq_restrict_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [ENNReal.toReal_ofReal (by have := hr.1; positivity), smul_eq_mul]
  ring

theorem quadratures (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) (j : Fin 3) :
    ‖cosine ψ n f r j‖ ^ 2 + ‖sine ψ n f r j‖ ^ 2 =
    2 * (‖coeff ψ (1,n) (f r j)‖ ^ 2 + ‖coeff ψ (-1,n) (f r j)‖ ^ 2) := by
  rw [cosine,sine,norm_mul,Complex.norm_I,one_mul]
  exact parallelogram_law_with_norm ℂ _ _

theorem both (ψ : ℝ) (n : ℤ) (f : Field) (r : ℝ) :
    polarized ψ n f false r + polarized ψ n f true r =
      2 * (density ψ f (1,n) r + density ψ f (-1,n) r) := by
  simp only [polarized, Bool.false_eq_true, ↓reduceIte, density, Fin.sum_univ_three]
  linear_combination quadratures ψ n f r 0 + quadratures ψ n f r 1 + quadratures ψ n f r 2

theorem polarized_energy {a k ψ : ℝ} {n : ℤ} {e h : Field}
    {p : System a (Complex.I * k)} (hk : 0 < k) (rep : Represents ψ n e h p)
    {r : ℝ} (hr : r ∈ Ioo 0 a) :
    Real.pi * polarized ψ n e false r = Dipole.angular k r (p.er 0) (p.er 0 - p.hp 0) ∧
    Real.pi * polarized ψ n h true r = Dipole.angular k r (p.hp 0) (p.er 0 - p.hp 0) := by
  obtain ⟨e₁,e₂,e₃,h₁,h₂,h₃⟩ := rep r hr
  obtain ⟨ez,hz,er,ep,hr',hp⟩ := System.complete hk.ne' p hr
  have d : Mode.quad k (p.er 0) (p.hp 0) * (r:ℂ)^2 =
      ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (p.er 0 - p.hp 0) := by
    unfold Mode.quad
    push_cast
    ring
  simp only [polarized, Bool.false_eq_true, ↓reduceIte, e₁,e₂,e₃,h₁,h₂,h₃,
    ez,hz,er,ep,hr',hp,d,Dipole.angular]
  rw [show -p.er 0 + (↑(k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (p.er 0 - p.hp 0) =
    -(p.er 0 - ↑(k ^ 2 * r ^ 2 / 4 : ℝ) * (p.er 0 - p.hp 0)) by ring]
  simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  constructor <;> ring

theorem budget {ε L a k ψ : ℝ} (n : ℤ) (f : Field) (mag : Bool)
    (w P : ℂ) (he : 0 < ε) (hl : 0 < L) (ha : 0 < a)
    (hf : Torus.finite (radial ε L a) f)
    (eq : ∀ r ∈ Ioo 0 a, Real.pi * polarized ψ n f mag r = Dipole.angular k r w P) :
    Dipole.bore ε L k a w P ≤
      modes (radial ε L a) ψ f (1,n) + modes (radial ε L a) ψ f (-1,n) := by
  have hp := Real.pi_pos
  have hi (i) := integrable_density _ ψ f hf i
  have hθ : Continuous (fun r => Dipole.angular k r w P / (2 * Real.pi)) := by
    simp_rw [Dipole.angular_cancel]
    fun_prop
  have hfin : Integrable (fun r => Dipole.angular k r w P / (2 * Real.pi))
      (radial ε L a) := by
    rw [radial, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hg : Continuous (fun r => ε * Real.pi * L / 2 * r *
        (Dipole.angular k r w P / (2 * Real.pi))) :=
      (continuous_const.mul continuous_id).mul hθ
    have ht := (hg.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := 0) (b := a))).mono_set Ioo_subset_Icc_self
    apply ht.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [ENNReal.toReal_ofReal (by have := hr.1; positivity), smul_eq_mul]
  have heq : Dipole.bore ε L k a w P =
      ∫ r, Dipole.angular k r w P / (2 * Real.pi) ∂radial ε L a := by
    rw [integral_radial he hl ha, Dipole.bore]
    simp_rw [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_div]
    field_simp
    ring
  rw [heq,modes,modes,← integral_add (hi _) (hi _)]
  apply integral_mono_ae hfin ((hi _).add (hi _))
  filter_upwards [inside ε L a] with r hr
  rw [← eq r hr, div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ polarized ψ n f (!mag) r := by cases mag <;> simp [polarized] <;> positivity
  have hboth := both ψ n f r
  have hle : polarized ψ n f mag r ≤ 2 * (density ψ f (1,n) r + density ψ f (-1,n) r) := by
    cases mag <;> simp only [Bool.not_true, Bool.not_false] at hpos ⊢ <;> linarith
  rw [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left hle hp.le]

theorem backward {L ψ : ℝ} {e h : Field} {ρ : Measure ℝ} (hl : 0 < L)
    (hs : Standing ρ ψ e h) :
    ∃ anti : Bool, ψ = (if anti then Real.pi else 0) ∧
      (∀ i, modes ρ ψ e (partner anti i) = modes ρ ψ e i) ∧
      (∀ i, modes ρ ψ h (partner anti i) = modes ρ ψ h i) := by
  obtain ⟨anti, hp, b, hb, he, hh⟩ := hs
  refine ⟨anti,hp,?_⟩
  rw [hp, real_modes ρ L hl.ne',real_modes ρ L hl.ne']
  exact ⟨fun i => Floquet.paired average ρ angle (height L) L anti i e b hb he,
    fun i => Floquet.paired average ρ angle (height L) L anti i h (-b) (by simpa) hh⟩

/-- All terms in the dipole energy bounds come from the two fields.
Exterior energies are arbitrary and nonnegative. -/
theorem dipole {ε L a k η ω ψ : ℝ} {n : ℤ} (standing : Bool)
    (e h : Field) (p : System a (Complex.I * k)) (u v : ℝ)
    (he : 0 < ε) (hl : 0 < L) (ha : 0 < a) (hk : 0 < k) (hη : 0 < η)
    (hω : 0 < ω) (vac : ω * ε = k / η) (sync : axial ψ L (0,n) = k)
    (ef : Torus.finite (radial ε L a) e) (hf : Torus.finite (radial ε L a) h)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : energy (radial ε L a) e + u = energy (radial ε L a) h + v)
    (pos : 0 < energy (radial ε L a) e + u)
    (hs : standing = true → Standing (radial ε L a) ψ e h)
    (rep : Represents ψ n e h p) :
    let U := (energy (radial ε L a) e + u) + (energy (radial ε L a) h + v)
    let E := p.er 0 - p.hp 0
    let s := p.er 0 + p.hp 0
    let V := (L:ℂ) * E
    1 / wave standing * (Real.pi * (k*a)^2 / (η*(k*L))) *
        Dipole.bracket (k*a) L E s V ≤ ω * U ∧
    ‖V‖^2 / (ω * U) ≤ Dipole.ceiling (wave standing) η (k*L) (k*a) 12 ∧
    (p.hp 0 = 0 ∨ p.er 0 = 0 →
      ‖V‖^2 / (ω * U) ≤ Dipole.ceiling (wave standing) η (k*L) (k*a) 48) := by
  let ρ := radial ε L a
  let electric : Spectrum := ⟨_,nonneg ρ ψ e,_,integrated ρ ψ e ef,u,hu⟩
  let magnetic : Spectrum := ⟨_,nonneg ρ ψ h,_,integrated ρ ψ h hf,v,hv⟩
  let m : Cell := ⟨electric,magnetic,ω,hω,congrArg (ω * ·) eq.symm⟩
  have hU : 0 < m.energy := add_pos pos (eq ▸ pos : 0 < energy ρ h + v)
  have be := budget n e false (p.er 0) (p.er 0 - p.hp 0) he hl ha ef
    (fun _ hr => (polarized_energy hk rep hr).1)
  have bh := budget n h true (p.hp 0) (p.er 0 - p.hp 0) he hl ha hf
    (fun _ hr => (polarized_energy hk rep hr).2)
  have data := Dipole.from_projection m n standing (p.er 0) (p.hp 0) he hl hk ha hη hU vac
    be bh (fun hsw => by
      obtain ⟨anti,hψ,h₁,h₂⟩ := backward hl (hs hsw)
      exact ⟨anti,by rw [← hψ,sync]; exact hk.ne',h₁,h₂⟩)
  exact ⟨Dipole.cusp_bound data,Dipole.universal_ceiling data,Dipole.pure_ceiling data⟩

end
end Cavity.Cylinder
