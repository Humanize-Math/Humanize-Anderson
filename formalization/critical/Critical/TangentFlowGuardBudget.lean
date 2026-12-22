import Critical.TangentFlowGuardRate


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Discard
variable {A J g H : ℝ}

theorem enough (hQ : 40 ≤ Real.exp A) (hs : (radiusTime t)⁻¹ ≤ Real.exp A^6)
    (hj : Real.exp (-A) ≤ J) (hg : Real.exp (-A) ≤ g^3) (hh : 0 ≤ H) :
    2*Real.exp A^8*(Real.exp (-25*A)*H) ≤ J*g^3*H/4 ∧
    ∀ k, 6*(Real.exp A^8)^2*(Real.exp (-25*A)*H*planeFee (radiusTime t) k) ≤
      J*g^3*H*weight (radiusTime t) k/6 := by
  have h₀ : 0 ≤ A := Real.exp_le_exp.mp (by rw [Real.exp_zero]; linarith only [hQ])
  have hjg := mul_le_mul hj hg (Real.exp_pos _).le ((Real.exp_pos _).le.trans hj)
  have he : Real.exp (-A)*Real.exp (-A) = Real.exp (-2*A) := by
    rw [← Real.exp_add]; ring_nf
  rw [he] at hjg
  have hc : 8*Real.exp A^8*Real.exp (-25*A) ≤ J*g^3 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 8 ≤ Real.exp A by linarith only [hQ])
        (by positivity : 0 ≤ Real.exp A^8)) (Real.exp_pos _).le) (le_trans ?_ hjg)
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [h₀]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc hh)
  intro k
  have hp := planeFee_pos (pos t).le k
  have ht := pos t
  have hs' : Real.exp (-6*A) ≤ radiusTime t := by
    rw [show -6*A = -(6*A) by ring,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) ht]
    exact hs.trans_eq (by rw [← Real.exp_nat_mul];push_cast;rfl)
  have ha : 36*(Real.exp A^8)^2*Real.exp (-25*A) ≤ J*g^3*radiusTime t := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 36 ≤ Real.exp A by linarith only [hQ])
        (by positivity : 0 ≤ (Real.exp A^8)^2)) (Real.exp_pos _).le) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul hjg hs' (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans hjg))
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    push_cast
    ring_nf
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ha
    (mul_nonneg hh hp.le)).trans ?_)
  · ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (warm_le ht.le k) (mul_nonneg ((Real.exp_pos _).le.trans hjg) hh))
  unfold planeFee
  ring

end Discard

end Critical.Tangent.Cubic
