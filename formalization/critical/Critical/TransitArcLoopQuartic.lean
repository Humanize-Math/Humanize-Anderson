import Critical.TangentFlowCharacter
import Critical.TangentFlowWarmDuoMeasure
import Critical.TransitArcLoopTiles



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopQuarticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance loopQuarticProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal


open TwoLoop.Return.Difference.Fourth (character_cost cost cost_neg cost_le)

def side (k : I) : Fin 5 → I := ![k+k,-(k+k),k,-k,0]
def mult : Fin 5 → ℂ := ![1,1,-4,-4,6]

def angular (f : I → ℂ) (k : I) := f k + f (-k) - 2*f 0

theorem angular_four (f : I → ℂ) (k : I) :
    ∑ i, mult i * f (side k i) = angular f (k+k) - 4*angular f k := by
  simp [Fin.sum_univ_succ,mult,side,angular]
  ring

theorem fourth_mode (k : I) (x : UnitTorus) :
    ‖∑ i, mult i * χ (side k i) x‖ ≤ 256 * frequency k^2 * dist x 0 ^ 4 := by
  have he : χ k x * χ (-k) x = 1 := by
    rw [← compactTorusCharacter_add_modes,add_neg_cancel,char_zero]
  have h₀ : (χ k x-1)*(χ (-k) x-1) = 2-χ k x-χ (-k) x := by
    rw [sub_mul,mul_sub,he]
    ring
  have hu : ∑ i, mult i * χ (side k i) x = ((χ k x-1)*(χ (-k) x-1))^2 := by
    rw [angular_four (fun i => χ i x),h₀]
    simp only [angular,neg_add_rev,compactTorusCharacter_add_modes,char_zero]
    linear_combination -2 * he
  rw [hu,norm_pow,norm_mul]
  have hm := mul_le_mul (character_cost k x) (character_cost (-k) x) (norm_nonneg _)
    ((norm_nonneg _).trans (character_cost k x))
  rw [cost_neg,← sq,mul_pow] at hm
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hc := pow_le_pow_left₀ (TwoLoop.Return.Difference.Fourth.cost_nonneg k) (cost_le k) 2
  rw [mul_pow,Real.sq_sqrt hf] at hc
  exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hm.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) 2).trans_eq (by ring)

theorem angular_phases (k l j : I) (p q z : Ends) (c : ℂ) :
    ‖∑ i, mult i * phase l (side k i) p * phase (side k i) j q * phase j l z * c‖ ≤
      256*frequency k^2*dist (q.1-p.2) 0^4 * ‖c‖ := by
  have he (v) : phase l v p * phase v j q = χ v (q.1-p.2) * phase l j (p.1,q.2) := by
    rw [← phase_diag (q.1,p.2) v]
    unfold phase
    ring
  simp_rw [mul_assoc (mult _) (phase _ _ p) (phase _ _ q),he,← mul_assoc (mult _)]
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,norm_mul,norm_mul,norm_mul,
    phase_norm,phase_norm,mul_one,mul_one]
  exact mul_le_mul_of_nonneg_right (fourth_mode k _) (norm_nonneg _)

end Warm
end Critical.Tangent.Cubic
