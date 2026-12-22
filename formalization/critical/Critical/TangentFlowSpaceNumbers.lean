import Critical.TangentFlowSpaceMatch
import Critical.TangentFlowSmall
import Critical.TangentFlowSpaceNormalize


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceNumbersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceNumbersProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-- The extra factor over a pointwise L⁴ estimate is bounded by the 72nd
    power of a small spatial scale. We allow any smaller dynamic exponent. -/
def reach (N : ℝ) := N^(1/40000000:ℝ)
def grading (N : ℝ) := (N^2)⁻¹
def insertionRate (N : ℝ) := (N^3)⁻¹

variable {N θ : ℝ}

theorem reach_large : Tendsto reach atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40000000)

theorem reach_power (hn : 0 < N) : allowanceScale N = reach N ^ 100 := by
  rw [reach,allowanceScale,← Real.rpow_mul_natCast hn.le]
  norm_num

theorem reach_le (hn : 1 ≤ N) : reach N ^ 100 ≤ N := by
  rw [← reach_power (zero_lt_one.trans_le hn)]
  exact Real.rpow_le_self_of_one_le hn (by norm_num)

/-- A finite collection of additional upper limits on θ is harmless. -/
theorem smaller_exponent {a : ℝ} (ha : 0 < a) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ a ∧ ∀ θ : ℝ, θ ≤ θ₀ → θ ≤ 1/100000000 :=
  ⟨min a (1/100000000),lt_min ha (by norm_num),min_le_left _ _,
    fun _ h => h.trans (min_le_right _ _)⟩

theorem bulk_numeric (B t : ℝ) :
    2048000000*4000257*(overhead (B*t^4) t*massFactor t)^2 =
      (2048000000*4000257*(overhead B 1*massFactor 1)^2) * t^72 := by
  unfold overhead massFactor
  ring

theorem cut_numeric (B t j : ℝ) :
    8000514*overhead (B*t^4) t*cutFactor t j =
      (8000514*overhead B 1*cutFactor 1 1) * t^34 * j := by
  unfold overhead cutFactor
  ring

structure Ledger (N B : ℝ) : Prop where
  large : 1 ≤ N
  wide : 1 ≤ reach N
  space : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
    CellBudget s (reach N) (B*(reach N)^4)
  arc : 2048000000*4000257*(overhead (B*(reach N)^4) (reach N)*massFactor (reach N))^2 ≤
    allowanceScale N
  jump : 8000514*overhead (B*(reach N)^4) (reach N)*
    cutFactor (reach N) (insertionRate N) ≤ grading N

theorem ledger : ∃ B, ∀ᶠ N in atTop, Ledger N B := by
  obtain ⟨B,hB,hb⟩ := cell_budget
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),reach_large.eventually (eventually_ge_atTop 1),
    reach_large.eventually (eventually_ge_atTop
      (2048000000*4000257*(overhead B 1*massFactor 1)^2)),
    reach_large.eventually (eventually_ge_atTop
      (8000514*overhead B 1*cutFactor 1 1))] with N hn hr h₁ h₂
  have hp := zero_lt_one.trans_le hn
  have hh := zero_lt_one.trans_le hr
  refine ⟨hn,hr,fun hs hu => hb hs hu hr,?_,?_⟩
  · rw [bulk_numeric,reach_power hp]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
      ((le_of_eq (pow_succ' _ 72).symm).trans (pow_le_pow_right₀ hr (by decide)))
  rw [cut_numeric]
  have hc : (8000514*overhead B 1*cutFactor 1 1) * reach N ^ 34 ≤ N :=
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
      ((le_of_eq (pow_succ' _ 34).symm).trans
        ((pow_le_pow_right₀ hr (by decide)).trans (reach_le hn)))
  unfold insertionRate grading
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N^3)⁻¹)).trans_eq (by field_simp;ring)

end Warm

end Critical.Tangent.Cubic
