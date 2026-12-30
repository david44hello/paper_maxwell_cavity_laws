-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Jacket

@[expose] public section

/-! The terminal error follows by applying the mean value theorem once
to each component of the rescaled jacket system. -/
namespace Cavity.Jacket
open Filter Set
open scoped Topology

theorem variation {f h : ℝ → ℝ} {k a M δ : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hc : ContinuousOn h (Icc 0 1))
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (δ * (k*f t - h t / (a+δ*t))) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ |h t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |h x - h 0| ≤ δ * (k*M + M/a) := by
  rcases hx.1.eq_or_lt with he | hp
  · rw [← he,sub_self,abs_zero]
    positivity
  have hcont := hc.mono (Icc_subset_Icc (le_refl 0) hx.2)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope h
    (fun y => δ * (k*f y - h y / (a+δ*y))) hp hcont
    (fun y hy => hh y ⟨hy.1,hy.2.trans_le hx.2⟩)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
  have hden : a ≤ a+δ*t := le_add_of_nonneg_right (mul_nonneg hd ht'.1)
  have htpos := ha.trans_le hden
  obtain ⟨bf,bh⟩ := b t ht'
  have haux : |k*f t - h t / (a+δ*t)| ≤ k*M + M/a := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hk, abs_div, abs_of_pos htpos]
    exact add_le_add (mul_le_mul_of_nonneg_left bf hk.le)
      ((div_le_div_of_nonneg_right bh htpos.le).trans
        (div_le_div_of_nonneg_left hm ha hden))
  rw [sub_zero] at heq
  rw [← (eq_div_iff hp.ne').mp heq, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_pos hp]
  exact (mul_le_of_le_one_right (by positivity) hx.2).trans
    (mul_le_mul_of_nonneg_left haux hd)

theorem terminal_bound {f h : ℝ → ℝ} {k a M δ β lam B : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hβ : 0 < β) (hl : |lam| ≤ B)
    (fc : ContinuousOn f (Icc 0 1)) (hc : ContinuousOn h (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (-k * (lam - δ/β^2) * h t) t)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (δ * (k*f t - h t / (a+δ*t))) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ |h t| ≤ M) :
    |f 1 - (f 0 - k*lam*h 0)| ≤ (k*B*(k*M+M/a) + k*M/β^2) * δ := by
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f
    (fun y => -k * (lam - δ/β^2) * h y) zero_lt_one fc hf
  rw [sub_zero, div_one] at heq
  have e : f 1 - (f 0 - k*lam*h 0) =
      -(k * lam) * (h t - h 0) + k*δ/β^2*h t := by
        simp only [div_eq_mul_inv] at heq ⊢
        linarith only [heq]
  rw [e]
  have ht' := Ioo_subset_Icc_self ht
  have hmvt := variation hk ha hm hd hc hh b ht'
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_of_pos hk, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ k*δ/β^2)]
  have hB := (abs_nonneg _).trans hl
  calc
    _ ≤ k * B * (δ * (k*M + M/a)) + k*δ/β^2 * M := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hl hk.le) hmvt
          (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (b t ht').2 (by positivity))
    _ = _ := by ring

/-- Continuous dependence and a common bound on the rescaled fields
are the only parameter estimates needed in this form of the tuning result. -/
theorem tuned_ode {f h : ℝ → ℝ → ℝ → ℝ} {k a M β l u f₀ h₀ : ℝ}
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
  let B := |l| + |u|
  let C := k*B*(k*M+M/a) + k*M/β^2
  have bound (x : ℝ) (hx : x ∈ Icc l u) (δ : ℝ) (hd : δ ∈ Icc (0:ℝ) 1) :
      |f x δ 1 - (f₀ - k*x*h₀)| ≤ C*δ := by
    obtain ⟨h₁,h₂,fc,hc,df,dh,b⟩ := data x hx δ hd
    have hb : |x| ≤ B := by
      unfold B
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,neg_le_abs l,le_abs_self u,abs_nonneg u,abs_nonneg l]
    rw [← h₁,← h₂]
    exact terminal_bound hk ha hm hd.1 hβ hb fc hc df dh b
  refine ⟨C / (k*h₀), exists_tuning (C := C) hf₀ hk hh₀ hl hu ?_ ?_⟩
  · intro x hx
    have hzero := bound x hx 0 ⟨le_rfl,zero_le_one⟩
    rw [mul_zero, abs_nonpos_iff] at hzero
    exact sub_eq_zero.mp hzero
  · have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with δ hp hlt
    have hd : δ ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hp,hlt.le⟩
    exact ⟨continuous δ hd,fun x hx => bound x hx δ hd⟩

end Cavity.Jacket
