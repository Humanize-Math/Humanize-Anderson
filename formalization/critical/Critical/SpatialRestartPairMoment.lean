import Critical.SpatialRestartPairSpec



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderPairMomentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

private theorem movement_aux (hs : 0 < s) {d f z B : ℝ}
    (h₁ : s*z ≤ B) (h₂ : Real.sqrt s*d*z ≤ 3*B) :
    (Real.sqrt (s*f)+4*Real.sqrt f*d)*z ≤ 13*Real.sqrt (s*f)/s*B := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,Real.sqrt_mul hs.le]
  let w := Real.sqrt s*Real.sqrt f
  have hw : 0 ≤ w := by unfold w;positivity
  calc
    _ = w*(s*z)+4*w*(Real.sqrt s*d*z) := by
      unfold w
      linear_combination -4*Real.sqrt f*d*z*(Real.sq_sqrt hs.le)
    _ ≤ w*B + 4*w*(3*B) := add_le_add (mul_le_mul_of_nonneg_left h₁ hw)
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by unfold w;ring

theorem Near.movement (hc : CellBudget s r C) {p q : Ends}
    (h : Near s r (span₂ p q) (A/s^6) u) (f : ℝ) :
    (Real.sqrt (s*f) + 4*Real.sqrt f*span₂ p q)*‖u‖ ≤
      (13*Real.sqrt (s*f)/s * (Real.exp 2*(A/s^6)*(1024*s*r^4))) *
        cellProfile s r (span₂ p q) 3 := by
  have hs := hc.positive
  let B := Real.exp 2*(A/s^6)*(1024*s*r^4)*cellProfile s r (span₂ p q) 3
  have hm (x y : UnitTorus) (hxy : dist x y ≤ span₂ p q) :
      s*‖u‖ ≤ B ∧ Real.sqrt s*dist x y*‖u‖ ≤ B := by
    have hu := h.weighted hc (x-y)
      (by rw [dist_zero_right,← dist_eq_norm];exact hxy) (by decide : 3 ≤ 7)
    have hc' := char_weight hs (x-y)
    rw [dist_zero_right,← dist_eq_norm] at hc'
    refine ⟨(mul_le_mul_of_nonneg_right hc'.1 (norm_nonneg _)).trans hu,
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hu⟩
    nlinarith only [Real.sq_sqrt hs.le,hc'.1,hc'.2.1,sq_nonneg (Real.sqrt s-dist x y)]
  have hp := hm p.1 p.2 (by unfold span₂ legs;exact le_add_of_nonneg_right (by positivity))
  have hq := hm p.1 q.1 (by
    unfold span₂ legs
    exact (le_add_of_nonneg_right dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg))
  have hu := hm p.1 q.2 (by
    unfold span₂ legs
    exact (le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg))
  rw [mul_assoc (13*Real.sqrt _/s)]
  refine movement_aux hs hp.1 ?_
  change Real.sqrt s*(dist p.1 p.2+(dist p.1 q.1+dist p.1 q.2))*‖u‖ ≤ 3*B
  linarith only [hp.2,hq.2,hu.2]

end Warm
end Critical.Tangent.Cubic

