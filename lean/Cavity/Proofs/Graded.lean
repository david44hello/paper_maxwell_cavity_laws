-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Graded

open Filter Topology

variable {η k hmin hmax : ℝ}

namespace Radial

variable (s : Radial η k hmin hmax)

theorem energy_pos : 0 < 4 * s.U := mul_pos (by norm_num) s.U_pos

theorem numerator_pos : 0 < 2 * η * k * s.U :=
  mul_pos (mul_pos (mul_pos (by norm_num) s.eta_pos) s.k_pos) s.U_pos

theorem cap_pos (t : Radial η k hmin hmax) : 0 < η * k * hmax / 2 :=
  div_pos (mul_pos (mul_pos t.eta_pos t.k_pos) t.hmax_pos) (by norm_num)

theorem balance :
    s.D = 1 - s.J / (4 * s.U) + s.Eh / (4 * s.U) + s.grad / (4 * s.U) := by
  have hu := s.U_pos
  have he : s.Mh = 4 * s.U - s.J + s.Eh + s.grad := by
    linarith only [s.radial]
  rw [D, he]
  field_simp

theorem piecewise_D (hflat : s.grad = 0) :
    s.D = 1 - s.J / (4 * s.U) + s.Eh / (4 * s.U) := by
  rw [s.balance, hflat, zero_div, add_zero]

theorem D_nonneg (hm : 0 ≤ s.M) : 0 ≤ s.D :=
  div_nonneg ((mul_nonneg s.hmin_nonneg hm).trans s.lower) s.energy_pos.le

/-- In the core case the positive magnetic trace is a separate analytic premise. -/
theorem D_pos (hm : 0 < s.M) (hh : 0 < hmin) : 0 < s.D :=
  div_pos ((mul_pos hh hm).trans_le s.lower) s.energy_pos

theorem M_pos (hd : 0 < s.D) : 0 < s.M := by
  rw [D, lt_div_iff₀ s.energy_pos, zero_mul] at hd
  by_contra! hm
  exact (hd.trans_le s.upper).not_ge
    (mul_nonpos_of_nonneg_of_nonpos s.hmax_pos.le hm)

theorem G_pos (hm : 0 < s.M) : 0 < s.G := by
  rw [s.factor]
  exact div_pos s.numerator_pos hm

theorem support (hm : 0 < s.M) :
    η * k * hmin / (2 * s.G) ≤ s.D ∧ s.D ≤ η * k * hmax / (2 * s.G) := by
  have hη := s.eta_pos
  have hk := s.k_pos
  have hu := s.U_pos
  have scale (h : ℝ) : η * k * h / (2 * s.G) = h * s.M / (4 * s.U) := by
    rw [s.factor]
    field_simp
    ring
  rw [scale hmin, scale hmax, D]
  exact ⟨div_le_div_of_nonneg_right s.lower s.energy_pos.le,
    div_le_div_of_nonneg_right s.upper s.energy_pos.le⟩

theorem enclosure (hd : 0 < s.D) :
    η * k * hmin / 2 / s.D ≤ s.G ∧ s.G ≤ η * k * hmax / 2 / s.D := by
  have hm := s.M_pos hd
  have hg : 0 < 2 * s.G := mul_pos (by norm_num) (s.G_pos hm)
  obtain ⟨hl, hu⟩ := s.support hm
  rw [div_le_iff₀ hg] at hl
  rw [le_div_iff₀ hg] at hu
  constructor
  · rw [div_le_iff₀ hd]
    linarith only [hl]
  · rw [le_div_iff₀ hd]
    linarith only [hu]

theorem ceiling {d : ℝ} (hd : 0 < d) (hle : d ≤ s.D) :
    s.G ≤ η * k * hmax / 2 / d :=
  (s.enclosure (hd.trans_le hle)).2.trans
    (div_le_div_of_nonneg_left s.cap_pos.le hd hle)

theorem core_necessary (hflat : s.grad = 0) (hg : η * k * hmax / 2 < s.G) :
    s.Eh < s.J ∧ 0 < s.J := by
  have hj : s.Eh < s.J := by
    by_contra! h
    have hd : 1 ≤ s.D := by
      rw [D, le_div_iff₀ s.energy_pos]
      linarith only [s.radial, hflat, h]
    exact hg.not_ge (by simpa using s.ceiling zero_lt_one hd)
  exact ⟨hj, s.electric.trans_lt hj⟩

theorem strict_liner (hflat : s.grad = 0) (hj : s.J < 0) :
    s.G ≤ η * k * hmax / 2 / s.D ∧ η * k * hmax / 2 / s.D < η * k * hmax / 2 := by
  have hd : 1 < s.D := by
    rw [D, lt_div_iff₀ s.energy_pos]
    linarith only [s.radial, hflat, hj, s.electric]
  exact ⟨(s.enclosure (zero_lt_one.trans hd)).2, div_lt_self s.cap_pos hd⟩

/-- The same radial data apply to the transverse identity with M the sidewall
trace. The endcap trace contributes additively to the total denominator. -/
theorem sidewall (hm : 0 < s.M) {Mcap Gtotal : ℝ} (hc : 0 ≤ Mcap)
    (ht : Gtotal = 2 * η * k * s.U / (s.M + Mcap)) : Gtotal ≤ s.G := by
  rw [ht, s.factor]
  exact div_le_div_of_nonneg_left s.numerator_pos.le hm (le_add_of_nonneg_right hc)

theorem graded {α : ℝ} (ha : α ∈ Set.Ico (0 : ℝ) 2)
    (hj : s.J = 0) (hgrad : -2 * α * s.U ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 / (1 - α / 2) := by
  have hp : 0 < 1 - α / 2 := by linarith only [ha.2]
  have hd : 1 - α / 2 ≤ s.D := by
    rw [D, le_div_iff₀ s.energy_pos]
    linarith only [s.radial, s.electric, hj, hgrad]
  exact ⟨s.M_pos (hp.trans_le hd), s.ceiling hp hd⟩

theorem graded_zero (hj : s.J = 0) (hgrad : 0 ≤ s.grad) :
    0 < s.M ∧ s.G ≤ η * k * hmax / 2 := by
  simpa using s.graded (α := 0) ⟨le_rfl, by norm_num⟩ hj (by simpa using hgrad)

end Radial

namespace Layers

variable {s : Radial η k hmin hmax} (L : Layers s)

theorem liner_sign (hl : L.ein ≤ L.eout) : s.J ≤ 0 := by
  rw [L.jump]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) L.nonneg

theorem core_sign (hc : L.eout ≤ L.ein) : 0 ≤ s.J := by
  rw [L.jump]
  exact mul_nonneg (sub_nonneg.mpr hc) L.nonneg

theorem liner_strict_iff (hl : L.ein < L.eout) : s.J < 0 ↔ 0 < L.A := by
  rw [L.jump]
  constructor
  · intro h
    by_contra! ha
    exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) ha)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hl)

theorem liner_D (hl : L.ein ≤ L.eout) :
    s.D = 1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U) := by
  rw [s.piecewise_D L.flat, abs_of_nonpos (L.liner_sign hl)]
  ring

theorem liner (hl : L.ein ≤ L.eout) :
    0 < s.M ∧
    s.G ≤ η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ∧
    η * k * hmax / 2 / (1 + s.Eh / (4 * s.U) + |s.J| / (4 * s.U)) ≤
      η * k * hmax / 2 := by
  have hd : 1 ≤ s.D := by
    rw [Radial.D, le_div_iff₀ s.energy_pos]
    linarith only [s.radial, L.flat, L.liner_sign hl, s.electric]
  have hp := zero_lt_one.trans_le hd
  rw [← L.liner_D hl]
  exact ⟨s.M_pos hp, (s.enclosure hp).2, div_le_self s.cap_pos.le hd⟩

theorem outer (hl : L.ein ≤ L.eout) {Rout : ℝ} (hr : hmax ≤ Rout) :
    s.G ≤ η * k * Rout / 2 := by
  obtain ⟨_, h₁, h₂⟩ := L.liner hl
  exact (h₁.trans h₂).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (mul_pos s.eta_pos s.k_pos).le) (by norm_num))

theorem loss_floor (hl : L.ein ≤ L.eout) {Rs tanδ p : ℝ}
    (hr : 0 < Rs) (ht : 0 < tanδ) (hp : 0 ≤ p) :
    2 * Rs / (η * k * hmax) ≤ p * tanδ + 2 * Rs / (η * k * hmax) ∧
    p * tanδ + 2 * Rs / (η * k * hmax) ≤ p * tanδ + Rs / s.G := by
  obtain ⟨hm, h₁, h₂⟩ := L.liner hl
  have hw := div_le_div_of_nonneg_left hr.le (s.G_pos hm) (h₁.trans h₂)
  rw [div_div_eq_mul_div, mul_comm Rs] at hw
  exact ⟨le_add_of_nonneg_left (mul_nonneg hp ht.le), add_le_add_right hw _⟩

end Layers

theorem growth {ι : Type*} {l : Filter ι} {freq lo hi : ι → ℝ} {c : ℝ}
    (m : ∀ i, Radial η (freq i) (lo i) (hi i))
    (hη : 0 < η) (hc : 0 < c) (hk : ∀ i, c ≤ freq i * lo i)
    (hm : ∀ i, 0 < (m i).M) (hd : Tendsto (fun i => (m i).D) l (𝓝 0)) :
    Tendsto (fun i => (m i).G) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun i => b * (m i).D) l (𝓝 (b * 0)) :=
    tendsto_const_nhds.mul hd
  have hb : b * 0 < η * c / 2 := by rw [mul_zero]; positivity
  filter_upwards [ht (Iio_mem_nhds hb)] with i hi'
  change b * (m i).D < η * c / 2 at hi'
  have hlo : 0 < lo i := by
    by_contra! hn
    exact (hc.trans_le (hk i)).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (m i).k_pos.le hn)
  have hp := (m i).D_pos (hm i) hlo
  refine le_trans ((le_div_iff₀ hp).2 ?_) ((m i).enclosure hp).1
  linarith only [hi', mul_le_mul_of_nonneg_left (hk i) hη.le]

section Spectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {Rs tanδ : ℝ} {p : V → ℝ} {T : V →ₗ[ℂ] V}

theorem LinerModes.rayleigh_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) (x : V) (hx : ‖x‖ = 1) :
    (inner ℂ x (T x)).im = 0 ∧
    p x * tanδ + 2 * Rs / (η * k * hmax) ≤ (inner ℂ x (T x)).re := by
  obtain ⟨s, L, hl, hp, hq⟩ := modes x hx
  rw [hq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, (L.loss_floor hl.le hr ht hp).2⟩

theorem LinerModes.eigenvalue_floor (modes : LinerModes η k hmin hmax Rs tanδ p T)
    (hr : 0 < Rs) (ht : 0 < tanδ) {z : ℂ} (hz : Module.End.HasEigenvalue T z) :
    z.im = 0 ∧ ∃ x : V, ‖x‖ = 1 ∧ T x = z • x ∧
      p x * tanδ + 2 * Rs / (η * k * hmax) ≤ z.re := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  let x := (‖v‖ : ℂ)⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
  have hx : ‖x‖ = 1 := by
    simpa [x, norm_smul] using inv_mul_cancel₀ hn
  have he : T x = z • x := by
    dsimp [x]
    rw [map_smul, hv.apply_eq_smul, smul_comm]
  have hq : inner ℂ x (T x) = z := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  have hf := modes.rayleigh_floor hr ht x hx
  rw [hq] at hf
  exact ⟨hf.1, x, hx, he, hf.2⟩

end Spectrum

end Cavity.Graded
