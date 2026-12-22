import Critical.SpatialRestartTiltTrace
import Critical.TangentFlowGuardMean

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

/-- Two external waves carrying one frequency and the two constant legs. -/
structure Shape (k i j l m : I) : Prop where
  balance : i+l=j+m
  first : frequency i ≤ frequency k
  second : frequency j ≤ frequency k
  third : frequency l ≤ frequency k
  fourth : frequency m ≤ frequency k
  count : frequency i + frequency j + frequency l + frequency m = 2*frequency k

theorem Shape.swap (h : Shape k i j l m) : Shape k l m i j := by
  refine ⟨?_,h.third,h.fourth,h.first,h.second,?_⟩
  · rw [add_comm, h.balance,add_comm]
  linear_combination h.count

theorem Shape.neg (h : Shape k i j l m) : Shape k (-i) (-j) (-l) (-m) := by
  constructor
  · rw [← neg_add,← neg_add,h.balance]
  all_goals simp only [opposite_frequency]
  · exact h.first
  · exact h.second
  · exact h.third
  · exact h.fourth
  · exact h.count

theorem Shape.row (k : I) : Shape k 0 k k 0 := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hz : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
  constructor <;> simp [hz,hf,two_mul]

theorem Shape.left (k : I) : Shape k 0 k 0 (-k) := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hz : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
  constructor <;> simp [hz,hf,two_mul,opposite_frequency]

theorem Shape.right (k : I) : Shape k k 0 (-k) 0 := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hz : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
  constructor <;> simp [hz,hf,two_mul,opposite_frequency]

theorem Shape.offset (k : I) : Shape k 0 0 k k := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hz : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
  constructor <;> simp [hz,hf,two_mul,opposite_frequency]

theorem Shape.legs (h : Shape k i j l m) (s : ℝ) :
    (leg s i * leg s j) * (leg s l * leg s m) = shade s k := by
  simp only [leg,shade,pow_two,← Real.exp_add]
  congr 1
  linear_combination -s/32*h.count

theorem opposite_phase (p : Ends) (k l : I) :
    Warm.phase k l p * Warm.phase (-k) (-l) p = 1 := by
  have h (x : UnitTorus) (w : I) :
      conj (torusOperatorModeFn 1 w x) * conj (torusOperatorModeFn 1 (-w) x) = 1 := by
    rw [← character,← character,← compactTorusCharacter_add_modes,add_neg_cancel,char_zero]
  have h' := congrArg (conj : ℂ → ℂ) (h p.2 l)
  simp only [map_mul,starRingEnd_self_apply,map_one] at h'
  simp only [Warm.phase]
  convert congrArg₂ (· * ·) (h p.1 k) h' using 1 <;> ring

def turn (p q : Ends) (i j l m : I) := Warm.phase i j p * Warm.phase l m q

theorem turn_second (p q : Ends) (h : Shape k i j l m) :
    ‖turn p q i j l m + turn p q (-i) (-j) (-l) (-m) - 2‖ ≤
      16*frequency k*span₂ p q^2 := by
  have ha := pair_phase p q h.balance h.first h.second h.third h.fourth
  have hb := pair_phase p q h.neg.balance h.neg.first h.neg.second h.neg.third h.neg.fourth
  let u := turn p q i j l m
  let v := turn p q (-i) (-j) (-l) (-m)
  have he : u*v = 1 := by
    unfold u v turn
    rw [mul_mul_mul_comm,opposite_phase,opposite_phase,mul_one]
  change ‖u+v-2‖ ≤ _
  rw [show u+v-2 = -((u-1)*(v-1)) by linear_combination he,norm_neg,norm_mul]
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  refine (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq ?_
  rw [← sq,mul_pow,mul_pow,Real.sq_sqrt hf]
  norm_num

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

