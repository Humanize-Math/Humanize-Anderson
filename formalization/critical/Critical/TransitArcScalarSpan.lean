import Critical.TransitArcScalarLongEntry
import Critical.TangentFlowSpaceTree
import Critical.TransitArcScalarLocalize


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovMixedTreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovMixedTreeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace LongEntry
open Cluster
variable [Fintype ι] {X : ι → (ℕ → Ω) → ℂ} {k : ι → ℕ}

def length (p : ι → Ends) (i : ι) := ∑ j, legs (p i).1 (p j)

theorem length_pos (p : ι → Ends) (i : ι) : 0 ≤ length p i :=
  Finset.sum_nonneg fun _ _ => legs_pos _ _

theorem far (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 6) (hd : 0 < length p i) :
    ∃ j : ι, ∃ v : Bool, Slots.span ι * (length p i / 800) ≤
      dist (p i).1 (if v then (p j).1 else (p j).2) := by
  by_contra! h
  have hm : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hn
  have hs : Slots.span ι ≤ 60 := by
    unfold Slots.span
    linarith only [hm]
  have hb (j) : legs (p i).1 (p j) ≤ 120*(length p i / 800) := by
    have hu := h j true
    have hv := h j false
    simp only [if_true,Bool.false_eq_true,if_false] at hu hv
    unfold legs
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hs (show 0 ≤ length p i / 800 by positivity)]
  have he : length p i ≤ ∑ _j : ι, 120*(length p i / 800) :=
    Finset.sum_le_sum fun j _ => hb j
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  linarith only [he,hd,mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 120*(length p i / 800) by positivity)]

theorem profile (hs : 0 < s) (hu : s ≤ 1)
    (hn : Fintype.card ι ≤ 6) :
    longShare s r (d/800) ≤ cellProfile s r d (2*Fintype.card ι-1) := by
  have hh : 2*(2*Fintype.card ι-1) ≤ 22 := by omega
  refine (div_le_self (show 0 ≤ Real.exp (-(2/r*(400*(d/800)/Real.sqrt s)))+s^22 by positivity)
    wireCost_large).trans ?_
  rw [cellProfile,← pow_mul,
    show 2/r*(400*(d/800)/Real.sqrt s) = d/(r*Real.sqrt s) by ring]
  exact add_le_add le_rfl (pow_le_pow_of_le_one hs.le hu hh)

end LongEntry
end Warm
end Critical.Tangent.Cubic
