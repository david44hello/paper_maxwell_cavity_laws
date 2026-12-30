-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Cavity.Defs.Fields
public import Cavity.Proofs.Mode

@[expose] public section

open Real
namespace Cavity.Mode
open Stress

private theorem rotate (p q : ℂ) (c s : ℝ) (cs : c^2 + s^2 = 1) :
    Complex.normSq (p * c + q * s) + Complex.normSq (p * s - q * c) =
      Complex.normSq p + Complex.normSq q := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (p.re^2 + p.im^2 + q.re^2 + q.im^2) * cs

private theorem horizontal (w d : ℂ) (c s : ℝ) (cs : c^2 + s^2 = 1) :
    Complex.normSq (w + d * ((c:ℂ)^2 - (s:ℂ)^2)) + Complex.normSq (2*d*c*s) =
      ‖w + d‖ ^ 2 * c ^ 2 + ‖w - d‖ ^ 2 * s ^ 2 := by
  have hc : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast cs
  have h := rotate ((w+d)*c) ((w-d)*s) c s cs
  rw [show (w+d)*c*c + (w-d)*s*s = w + d*((c:ℂ)^2 - (s:ℂ)^2) by
        linear_combination w * hc,
      show (w+d)*c*s - (w-d)*s*c = 2*d*c*s by ring] at h
  rw [h, Complex.normSq_eq_norm_sq ((w+d)*c), Complex.normSq_eq_norm_sq ((w-d)*s)]
  simp [mul_pow, Real.norm_eq_abs]

private theorem vertical (k r c : ℝ) (p : ℂ) :
    Complex.normSq (Complex.I * k * p * ((r:ℂ)*c)) = k^2 * r^2 * ‖p‖^2 * c^2 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [mul_pow, Real.norm_eq_abs]
  ring

theorem electric_energy (k r θ : ℝ) (u v : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (u-v)
    absSq (electric k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ))) =
      (‖u + d‖ ^ 2 + k^2 * r^2 * ‖u-v‖^2) * cos θ ^ 2 + ‖u-d‖^2 * sin θ ^ 2 := by
  intro d
  have hd : d = quad k u v * (r:ℂ)^2 := by unfold d quad; push_cast; ring
  have cs := Real.cos_sq_add_sin_sq θ
  rw [absSq, Fin.sum_univ_three]
  change Complex.normSq (u + quad k u v * (((r:ℂ)*cos θ)^2-((r:ℂ)*sin θ)^2)) +
      Complex.normSq (2 * quad k u v * ((r:ℂ)*cos θ) * ((r:ℂ)*sin θ)) +
      Complex.normSq (Complex.I * k * (u-v) * ((r:ℂ)*cos θ)) = _
  rw [vertical, show quad k u v * (((r:ℂ)*cos θ)^2-((r:ℂ)*sin θ)^2) =
        d * ((cos θ:ℂ)^2 - (sin θ:ℂ)^2) by rw [hd]; ring,
      show 2 * quad k u v * ((r:ℂ)*cos θ) * ((r:ℂ)*sin θ) = 2*d*cos θ*sin θ by rw [hd]; ring,
      horizontal u d _ _ cs]
  ring

theorem magnetic_energy (k r θ : ℝ) (u v : ℂ) :
    let d : ℂ := ((k ^ 2 * r ^ 2 / 4 : ℝ) : ℂ) * (u-v)
    absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ))) =
      ‖v+d‖ ^ 2 * cos θ ^ 2 + (‖v-d‖ ^ 2 + k^2 * r^2 * ‖u-v‖^2) * sin θ ^ 2 := by
  intro d
  have hd : d = quad k u v * (r:ℂ)^2 := by unfold d quad; push_cast; ring
  have cs := Real.cos_sq_add_sin_sq θ
  rw [absSq, Fin.sum_univ_three]
  change Complex.normSq (-2 * quad k u v * ((r:ℂ)*cos θ) * ((r:ℂ)*sin θ)) +
      Complex.normSq (v + quad k u v * (((r:ℂ)*cos θ)^2-((r:ℂ)*sin θ)^2)) +
      Complex.normSq (-Complex.I * k * (u-v) * ((r:ℂ)*sin θ)) = _
  simp only [neg_mul, Complex.normSq_neg]
  rw [vertical, show quad k u v * (((r:ℂ)*cos θ)^2-((r:ℂ)*sin θ)^2) =
        d * ((cos θ:ℂ)^2 - (sin θ:ℂ)^2) by rw [hd]; ring,
      show 2 * quad k u v * ((r:ℂ)*cos θ) * ((r:ℂ)*sin θ) = 2*d*cos θ*sin θ by rw [hd]; ring,
      add_comm (Complex.normSq (2*d*cos θ*sin θ)), horizontal v d _ _ cs]
  ring

theorem angular_from_fields (k r : ℝ) (u v : ℂ) :
    (∫ θ in (0:ℝ)..2*π, absSq (electric k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r u (u-v) ∧
    (∫ θ in (0:ℝ)..2*π, absSq (magnetic k u v (r * (cos θ : ℂ)) (r * (sin θ : ℂ)))) =
      Dipole.angular k r v (u-v) := by
  simp_rw [electric_energy, magnetic_energy]
  exact ⟨angular_integral k r u (u-v), angular_magnetic k r v (u-v)⟩

end Cavity.Mode
