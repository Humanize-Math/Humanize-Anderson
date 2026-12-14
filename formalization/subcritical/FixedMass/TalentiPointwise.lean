import FixedMass.TalentiCore
import Mathlib.Analysis.MeanInequalities

/-! The AM–GM estimate for the four diagonal derivatives of the triangular
transport, with the mixed terms handled by completion of squares. -/

open PAM4D

namespace FixedMass

private theorem talentiTrace {a : ℝ} (ha : 0 ≤ a) (D : Coordinates 4)
    (hd : ∀ i, 0 < D i) (hp : (∏ i, D i) = a^4) :
    4*a ≤ ∑ i, D i := by
  have hc : (∑ _i : Fin 4, (1:ℝ)) = ((4:ℕ):ℝ) := by simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ (1:ℝ)) D
    (fun _ _ ↦ zero_le_one) (hc.symm ▸ (by norm_num : (0:ℝ) < ((4:ℕ):ℝ)))
    (fun i _ ↦ (hd i).le)
  simp only [hc,Real.rpow_one,one_mul,hp,Real.pow_rpow_inv_natCast ha (by decide : (4:ℕ) ≠ 0)] at h
  norm_num at h
  linarith only [h]

set_option maxHeartbeats 600000 in
theorem talentiPointwise {v u r : ℝ} (hv : 0 < v) (hr : 0 < r) (hu : u^2 ≤ v^2)
    (T D g : Coordinates 4) (hd : ∀ i, 0 < D i)
    (hp : (∏ i, D i) = (r * v * talentiWeight T)^4) :
    4 * r^2 * ((talentiWeight T + 3) * v^4) ≤
      4 * r * (∑ i, (3 * v * u * g i * T i + v^3 * D i)) + 3 * (∑ i, (g i)^2) := by
  have hw : 0 < talentiWeight T := by
    unfold talentiWeight
    positivity
  have htrace := talentiTrace (mul_pos (mul_pos hr hv) hw).le D hd hp
  have hscale := mul_le_mul_of_nonneg_left htrace (show 0 ≤ 4*r*v^3 by positivity)
  have he (i : Fin 4) :
      0 ≤ 4*r*(3*v*u*g i*T i) + 3*(g i)^2 + 12*r^2*v^4*(T i)^2 := by
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 12*r^2*v^2*(T i)^2 by positivity)
    linarith only [hu',sq_nonneg (g i + 2*r*v*u*T i)]
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ he i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum ⊢
  unfold talentiWeight at hscale ⊢
  linarith only [hscale, hsum]

end FixedMass

