import FixedMass.RareRoughProfileRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_rare_geometric_polynomial_power
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) {Q q a : ℝ} (hQ : 0 ≤ Q)
    (hq : 0 < q) (hq₁ : q < 1) (ha : 0 < a) (hηQ : ∀ n, η n ≤ Q*q^n)
    (k : ℕ) : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^k*(η n)^a) atTop (𝓝 0) := by
  let d := -(a*Real.log q)
  have hd : 0 < d := neg_pos.mpr (mul_neg_of_pos_of_neg ha (Real.log_neg hq hq₁))
  have hJ : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) d hd).comp hJ).const_mul
    (Q^a*Real.exp d)
  rw [mul_zero] at hh
  have hConv : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^k*(Q*q^n)^a) atTop (𝓝 0) := by
    refine hh.congr fun n ↦ ?_
    let J := (n:ℝ)+1
    have hPow : (q^n)^a = Real.exp (-(d*(n:ℝ))) := by
      rw [Real.rpow_def_of_pos (pow_pos hq _),Real.log_pow]
      congr 1
      dsimp only [d]
      ring
    change (Q^a*Real.exp d)*(J^(k:ℝ)*Real.exp (-d*J)) = J^k*(Q*q^n)^a
    rw [Real.rpow_natCast, Real.mul_rpow hQ (pow_nonneg hq.le _),hPow]
    rw [show (Q^a*Real.exp d)*(J^k*Real.exp (-d*J)) =
        J^k*Q^a*(Real.exp (d+(-d*J))) by rw [Real.exp_add]; ring]
    rw [show d+(-d*J) = -(d*(n:ℝ)) by dsimp only [J]; ring,mul_assoc]
  exact squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hη n) _))
    (fun n ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hη n) (hηQ n) ha.le) (by positivity)) hConv

theorem tendsto_rare_small_radius_inverse_power_exp (η : ℕ → ℝ) (hη : ∀ n, 0 < η n)
    (hη₀ : Tendsto η atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n ↦ (η n)⁻¹^k*Real.exp (-(a/η n))) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n ↦ (η n)⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within η hη₀ (.of_forall hη)
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).comp hInv
  refine hh.congr fun n ↦ ?_
  change ((η n)⁻¹)^(k:ℝ)*Real.exp (-a*(η n)⁻¹) = _
  rw [Real.rpow_natCast,div_eq_mul_inv,neg_mul]

end FixedMass
