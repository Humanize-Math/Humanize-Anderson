import Critical.FastThetaArc
import Critical.FastColumnGains

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaProjectionOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

def baseBand (b x y : ℝ) (k : I) := b^2 * signal none x y k

def directionBand (b v x y : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  2*b*v * signal none x y k + b^2 * signal (some L) x y k

def chargeAt (J : Token) (x y d : ℝ) := charge J x y + |8*target J-d| *(y-x)

def projectionCost (b v x y : ℝ) (a L : Coordinates.Kinetic) :=
  (b^2+|2*b*v|)*chargeAt none x y (leading a) +
    b^2*chargeAt (some L) x y (leadingMark a L)

variable {b v : ℝ}

theorem projection_rate (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8)
    (b v : ℝ) (a L : Coordinates.Kinetic) :
    |b^2*(∑' k, signal none x y k) - leading a*b^2*(y-x)| +
    |(2*b*v*(∑' k, signal none x y k) + b^2*(∑' k, signal (some L) x y k)) -
      (2*leading a*b*v+leadingMark a L*b^2)*(y-x)| ≤ projectionCost b v x y a L := by
  let p := (∑' k, signal none x y k) - leading a*(y-x)
  let r := (∑' k, signal (some L) x y k) - leadingMark a L*(y-x)
  have he : |p| ≤ chargeAt none x y (leading a) :=
    displaced_rate hxy hu (leading a)
  have hh : |r| ≤ chargeAt (some L) x y (leadingMark a L) :=
    displaced_rate hxy hu (leadingMark a L)
  rw [show b^2*(∑' k, signal none x y k) - leading a*b^2*(y-x) = b^2*p by unfold p; ring,
    show (2*b*v*(∑' k, signal none x y k) + b^2*(∑' k, signal (some L) x y k)) -
      (2*leading a*b*v+leadingMark a L*b^2)*(y-x) = 2*b*v*p+b^2*r by unfold p r; ring]
  refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
  rw [abs_mul,abs_mul,abs_mul (b^2),abs_of_nonneg (sq_nonneg _),projectionCost,add_mul,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : Modes.Sample Ω} {σ H M E : ℝ} {P : Ω → UnitTorusOperator}

def Remainder (μ : Measure Ω) (d : Modes.Sample Ω) (s t x y : ℝ)
    (a L : Coordinates.Kinetic) (P : Ω → UnitTorusOperator) (σ E : ℝ) : Prop :=
  let b := primary μ d s a
  let v := velocity μ d s a L P σ
  ∀ T : Finset I, (∑ k ∈ T, (|band μ d s t a k - baseBand b x y k| +
    |bandMark μ d s t a L P σ k - directionBand b v x y L k|)) ≤ E

theorem Remainder.step (he : Remainder μ d s t x y a L P σ E)
    (h : Secure d s a H) (g : Secure d t a M) (hp : Mark P)
    (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8) :
    Contractions μ d s t a L P σ (y-x)
      (E + projectionCost (primary μ d s a) (velocity μ d s a L P σ) x y a L) := by
  let b := primary μ d s a
  let v := velocity μ d s a L P σ
  exact h.from_profiles g hp ((signal_sum none x y).hasSum.mul_left (b^2))
    (((signal_sum none x y).hasSum.mul_left (2*b*v)).add
      ((signal_sum (some L) x y).hasSum.mul_left (b^2)))
    (projection_rate hxy hu b v a L) he

end Critical.LinearFlow.Meter.Trace
