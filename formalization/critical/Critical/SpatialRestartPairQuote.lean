import Critical.SpatialRestartPairSpec



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairQuoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderPairQuoteProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

open Feed (duoScale Wide)
open Origin (root)

structure PairBudget (N σ A : ℝ) : Prop where
  plain : 13*A*(1/Real.sqrt N)^2 ≤ root N^5/N
  marked : 13*A*(1/Real.sqrt N)*duoScale N σ ≤ root N^15*σ/Real.sqrt N

theorem pair_budget (hn : Wide N) (hs : 0 ≤ σ) (ha : 1 ≤ A)
    (ht : 2048000000*4000257*A^2 ≤ allowanceScale N) : PairBudget N σ A := by
  have hp := zero_lt_one.trans_le hn.1
  have hr : 1 ≤ root N := Real.one_le_rpow hn.1 (by norm_num)
  have he : allowanceScale N ≤ root N :=
    Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)
  have hu : 13*A ≤ root N := by
    linarith only [ht,he,ha,sq_nonneg (A-1)]
  have he' : 13*A ≤ root N^5 := hu.trans (le_self_pow₀ hr (by decide))
  constructor
  · rw [div_pow,one_pow,Real.sq_sqrt hp.le,mul_one_div]
    exact div_le_div_of_nonneg_right he' hp.le
  · unfold duoScale
    calc
      _ = 13*A * ((root N^10*σ)/Real.sqrt N) := by ring
      _ ≤ root N^5 * ((root N^10*σ)/Real.sqrt N) :=
        mul_le_mul_of_nonneg_right he' (by have := zero_lt_one.trans_le hr;positivity)
      _ = _ := by ring

end Warm
end Critical.Tangent.Cubic

