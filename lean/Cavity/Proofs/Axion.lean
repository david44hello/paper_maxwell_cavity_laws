-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields

@[expose] public section

namespace Cavity.Axion

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem orthogonal_norm_sq {x y : F} (h : ⟪x, y⟫ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h' : ⟪y, x⟫ = 0 := by rw [real_inner_comm, h]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, h, h',
    real_inner_self_eq_norm_sq, add_zero, zero_add]

/-- Green orthogonality gives an attained minimum over all curl trials. -/
theorem isLeast_trialEnergy (w : F) (K : Submodule ℝ F)
    (hw : ∀ k ∈ K, ⟪w, k⟫ = 0) :
    IsLeast (trialEnergies w K) (‖w‖ ^ 2) := by
  constructor
  · exact ⟨0, K.zero_mem, by simp⟩
  · rintro a ⟨k, hk, rfl⟩
    rw [orthogonal_norm_sq (hw k hk)]
    exact le_add_of_nonneg_right (sq_nonneg _)

namespace HodgeData

variable {w : F} (d : HodgeData w)

theorem energy_split :
    d.Izz / 4 = ‖w‖ ^ 2 + ‖d.grad‖ ^ 2 + ‖d.harm‖ ^ 2 := by
  have h : ⟪w + d.grad, d.harm⟫ = 0 := by
    rw [inner_add_left, d.w_perp _ (d.M_le_K d.harm_mem),
      d.grad_perp _ d.harm_mem, add_zero]
  rw [← d.inertia, d.decomp, orthogonal_norm_sq h,
    orthogonal_norm_sq (d.w_perp _ d.grad_mem)]

/-- The harmonic component has exactly the harmonic pairings of `H₀`. -/
theorem harmonic_pairing (m : F) (hm : m ∈ d.M) :
    ⟪d.H₀, m⟫ = ⟪d.harm, m⟫ := by
  rw [d.decomp, inner_add_left, inner_add_left,
    d.w_perp m (d.M_le_K hm), d.grad_perp m hm, zero_add, zero_add]

theorem harm_eq_zero_iff :
    d.harm = 0 ↔ ∀ m ∈ d.M, ⟪d.H₀, m⟫ = 0 := by
  constructor
  · intro h m hm
    rw [d.harmonic_pairing m hm, h]
    simp
  · intro h
    have hh := h d.harm d.harm_mem
    rw [d.harmonic_pairing _ d.harm_mem, real_inner_self_eq_norm_sq] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

end HodgeData

namespace Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable (s : Spectrum E F)

theorem formFactor_nonneg (n : ℕ) : 0 ≤ s.formFactor n :=
  div_nonneg (sq_nonneg _) s.V_pos.le

theorem scale_pos : 0 < s.c ^ 2 * s.V :=
  mul_pos (pow_pos s.c_pos 2) s.V_pos

/-- Bilinear Parseval on the full positive electric subspace. -/
private theorem parseval (y : E) :
    HasSum (fun n : ℕ => ⟪s.e n, s.z⟫ * ⟪s.e n, y⟫) ⟪s.z, y⟫ := by
  have h : (fun n : ℕ => ⟪s.e n, s.z⟫ * ⟪s.e n, y⟫) =
      (fun n : ℕ => ⟪s.z, s.e n⟫ * ⟪s.e n, y⟫) := by
    funext n
    rw [real_inner_comm s.z (s.e n)]
  rw [h]
  exact s.e.hasSum_inner_mul_inner s.z y

/-- Unconditional completeness of the normalized form factors. -/
theorem hasSum_formFactor : HasSum s.formFactor 1 := by
  have h := (s.parseval s.z).div_const s.V
  rw [real_inner_self_eq_norm_sq, s.volume, div_self s.V_pos.ne'] at h
  change HasSum (fun n => ⟪s.e n, s.z⟫ ^ 2 / s.V) 1
  simpa only [pow_two] using h

theorem tsum_formFactor : (∑' n : ℕ, s.formFactor n) = 1 :=
  s.hasSum_formFactor.tsum_eq

/-- The convergent inverse-frequency moment from the weak solution. -/
theorem hasSum_inverseMoment :
    HasSum (fun n : ℕ => s.formFactor n / s.ω n ^ 2)
      (‖s.w‖ ^ 2 / (s.c ^ 2 * s.V)) := by
  have h : (fun n : ℕ => s.formFactor n / s.ω n ^ 2) =
      (fun n : ℕ => (⟪s.e n, s.z⟫ * ⟪s.e n, s.u⟫) / (s.c ^ 2 * s.V)) := by
    funext n
    unfold formFactor
    rw [s.coeff n]
    field_simp [s.c_pos.ne', s.V_pos.ne', (s.ω_pos n).ne']
  rw [h, ← s.green]
  exact (s.parseval s.u).div_const (s.c ^ 2 * s.V)

theorem moment_eq : s.moment = ‖s.w‖ ^ 2 / (s.c ^ 2 * s.V) :=
  s.hasSum_inverseMoment.tsum_eq

/-- The spectral moment multiplied by `c² V` is the minimum curl energy. -/
theorem moment_minimum (K : Submodule ℝ F)
    (hw : ∀ k ∈ K, ⟪s.w, k⟫ = 0) :
    IsLeast (trialEnergies s.w K) (s.moment * (s.c ^ 2 * s.V)) := by
  rw [s.moment_eq, div_mul_cancel₀ _ s.scale_pos.ne']
  exact isLeast_trialEnergy s.w K hw

variable (d : HodgeData s.w)

/-- Exact separation of the Neumann and harmonic energy deficits. -/
theorem moment_deficit :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) -
      ‖d.grad‖ ^ 2 / (s.c ^ 2 * s.V) - ‖d.harm‖ ^ 2 / (s.c ^ 2 * s.V) := by
  have hi : d.Izz = 4 * (‖s.w‖ ^ 2 + ‖d.grad‖ ^ 2 + ‖d.harm‖ ^ 2) := by
    linarith only [d.energy_split]
  rw [s.moment_eq, hi]
  field_simp [s.c_pos.ne', s.V_pos.ne']
  ring

theorem moment_le : s.moment ≤ d.Izz / (4 * s.c ^ 2 * s.V) := by
  rw [s.moment_deficit d]
  exact le_trans (sub_le_self _ (div_nonneg (sq_nonneg _) s.scale_pos.le))
    (sub_le_self _ (div_nonneg (sq_nonneg _) s.scale_pos.le))

theorem moment_eq_ceiling_iff :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) ↔
      d.grad = 0 ∧ d.harm = 0 := by
  rw [s.moment_deficit d]
  constructor
  · intro h
    have hz : (‖d.grad‖ ^ 2 + ‖d.harm‖ ^ 2) / (s.c ^ 2 * s.V) = 0 := by
      rw [add_div]
      linarith only [h]
    have ht := (div_eq_zero_iff.mp hz).resolve_right s.scale_pos.ne'
    have hg : ‖d.grad‖ ^ 2 = 0 := by
      linarith only [ht, sq_nonneg ‖d.grad‖, sq_nonneg ‖d.harm‖]
    have hh : ‖d.harm‖ ^ 2 = 0 := by linarith only [ht, hg]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hg),
      norm_eq_zero.mp (sq_eq_zero_iff.mp hh)⟩
  · rintro ⟨hg, hh⟩
    simp [hg, hh]

/-- The geometric input `hrev` combines Neumann uniqueness with the
boundary tangency characterization of revolution about the centroidal axis. -/
theorem moment_eq_ceiling_iff_revolution (Revolves : Prop)
    (hrev : d.grad = 0 ↔ Revolves) :
    s.moment = d.Izz / (4 * s.c ^ 2 * s.V) ↔
      Revolves ∧ ∀ m ∈ d.M, ⟪d.H₀, m⟫ = 0 := by
  rw [s.moment_eq_ceiling_iff d, hrev, d.harm_eq_zero_iff]

/-- Every individual mode satisfies the geometric bound. In particular
take `n = 0` when the basis is ordered by increasing frequency. -/
theorem mode_bound (n : ℕ) :
    4 * s.c ^ 2 * s.V / d.Izz * s.formFactor n ≤ s.ω n ^ 2 := by
  have ht : s.formFactor n / s.ω n ^ 2 ≤ s.moment := by
    unfold moment
    apply s.hasSum_inverseMoment.summable.le_tsum
    intros
    exact div_nonneg (s.formFactor_nonneg _) (sq_nonneg _)
  have hp : 0 < 4 * s.c ^ 2 * s.V :=
    mul_pos (mul_pos (by norm_num) (pow_pos s.c_pos 2)) s.V_pos
  have h := (div_le_div_iff₀ (pow_pos (s.ω_pos n) 2) hp).mp
    (ht.trans (s.moment_le d))
  rw [div_mul_eq_mul_div, div_le_iff₀ d.Izz_pos]
  linear_combination h

theorem lowest_mode_bound (hbright : 0 < s.formFactor 0) :
    0 < 4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ∧
    4 * s.c ^ 2 * s.V / d.Izz * s.formFactor 0 ≤ s.ω 0 ^ 2 := by
  refine ⟨?_, s.mode_bound d 0⟩
  exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num)
    (pow_pos s.c_pos 2)) s.V_pos) d.Izz_pos) hbright

end Spectrum

end Cavity.Axion
