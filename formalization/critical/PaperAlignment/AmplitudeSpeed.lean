import PaperAlignment.AmplitudeRay

/-! Product-rule corrections when converting q̇ and ḋ back to the
convention in the scalar sections of the appendix. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}
open Trajectory Shield.Method.Vary

variable {u N C K η : ℝ} {v : Body}

theorem exact_variation (hd : 0 < d) (hq : 0 ≤ q) (u : ℝ) (v : Body) :
    let V := physicalSpeed (d*Real.sqrt q) v
    d^2 * (varianceSpeed q d u v + (2*Real.pi^2)⁻¹*q^2) =
      V.2.1 + Gauge.leading (state c q d) * ((d*Real.sqrt q)^2)^2 - 2*d*q*u := by
  intro V
  change _ = -2*(d*Real.sqrt q)*v.2.1 + _ - _
  rw [scalar_leading,mul_pow d (Real.sqrt q),Real.sq_sqrt hq]
  unfold varianceSpeed
  field_simp
  ring

theorem scalar_velocity (hd : 0 < d) (hu : d ≤ 2) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hη : 0 ≤ η) (hv : v.2.2 = (-u) • scalarLine)
    (hk : ‖(physicalSpeed (d*Real.sqrt q) v).2.2‖ ≤ K * (d*Real.sqrt q)^2 * η)
    (he : |(physicalSpeed (d*Real.sqrt q) v).2.1 +
      Gauge.leading (state c q d) * ((d*Real.sqrt q)^2)^2| ≤ C * ((d*Real.sqrt q)^2)^2 * η) :
    |u| ≤ (4*K)*q*η ∧
    |varianceSpeed q d u v + (2*Real.pi^2)⁻¹*q^2| ≤ (4*C+4*K)*q^2*η := by
  have hh : |u| ≤ K * (d^2*q) * η := by
    change ‖-v.2.2‖ ≤ _ at hk
    rwa [norm_neg,hv,scalar_norm,abs_neg,mul_pow,Real.sq_sqrt hq] at hk
  have h₂ : d^2 ≤ 4 := by nlinarith only [hu,hd]
  constructor
  · exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ K*q*η by positivity)])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  conv_lhs => lhs;rw [← abs_of_pos (sq_pos_of_pos hd)]
  rw [← abs_mul,exact_variation (c:=c) hd hq]
  refine (abs_sub _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d*q),mul_pow d (Real.sqrt q),Real.sq_sqrt hq]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*d*q))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ C*d^2*q^2*η by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*K*d^2*q^2*η by positivity)]

#print axioms scalar_velocity
end Critical.Amplitude
