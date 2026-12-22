import Critical.FastThetaNearby

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaBillOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

def units (A : ℝ) := A + (wireCost none + (40*spreadCost+16*continuum))

theorem wire_marked (L : Coordinates.Kinetic) :
    wireCost (some L) ≤ (40*spreadCost+16*continuum)*‖L‖ := by
  rw [wireCost,cost,target,abs_neg,abs_mul,abs_div,abs_of_pos continuum_pos,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := mul_le_mul_of_nonneg_right (trMark_le L) continuum_pos.le
  linarith only [he]

namespace Near
variable (h : Near A)
include h

theorem limits :
    A ≤ units A ∧ wireCost none ≤ units A ∧ (40*spreadCost+16*continuum) ≤ units A := by
  have ha := h.positive
  have hc := continuum_pos
  have hs := spreadCost_pos
  have hh := wireCost_nonneg none
  unfold units
  exact ⟨le_add_of_nonneg_right (by positivity), (le_add_of_nonneg_right
    (by positivity : 0 ≤ 40*spreadCost+16*continuum)).trans (le_add_of_nonneg_left ha),
      (le_add_of_nonneg_left hh).trans (le_add_of_nonneg_left ha)⟩

theorem units_nonneg : 0 ≤ units A := h.positive.trans h.limits.1

theorem cost_bound (hxy : x ≤ y) (ha : ‖a‖ ≤ radius) :
    chargeAt none x y (leading a) ≤ units A*(Real.sqrt (radiusTime y)+‖a‖)*(y-x) ∧
    chargeAt (some L) x y (leadingMark a L) ≤
      units A*(Real.sqrt (radiusTime y)+‖a‖)*(y-x)*‖L‖ := by
  obtain ⟨ha',h₀,h₁⟩ := h.limits
  have hd := sub_nonneg.mpr hxy
  have ht := Real.sqrt_nonneg (radiusTime y)
  constructor
  · unfold chargeAt charge
    rw [←add_mul,mul_add (units A)]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right h₀ ht)
      ((h.value a ha).trans (mul_le_mul_of_nonneg_right ha' (norm_nonneg _)))) hd
  have hh := (wire_marked L).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg L))
  have hg := (h.derivative a ha L).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha' (norm_nonneg a)) (norm_nonneg L))
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh ht) hd)
    (mul_le_mul_of_nonneg_right hg hd)).trans_eq (by ring)

def price (A b v x y : ℝ) (a L : Coordinates.Kinetic) :=
  (b^2+|2*b*v| + b^2*‖L‖) * units A*(Real.sqrt (radiusTime y)+‖a‖)*(y-x)

theorem projection (hxy : x ≤ y) (ha : ‖a‖ ≤ radius) (b v : ℝ) (L : Coordinates.Kinetic) :
    projectionCost b v x y a L ≤ price A b v x y a L := by
  obtain ⟨hg,hh⟩ := h.cost_bound (L := L) hxy ha
  unfold projectionCost price
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ b^2+|2*b*v|))
    (mul_le_mul_of_nonneg_left hh (sq_nonneg b))).trans_eq ?_
  ring

end Near

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : Modes.Sample Ω} {σ H M E : ℝ} {P : Ω → UnitTorusOperator}

theorem Remainder.bound (he : Remainder μ d s t x y a L P σ E)
    (h : Secure d s a H) (g : Secure d t a M) (hp : Mark P)
    (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8) (ha : ‖a‖ ≤ radius) (hA : Near A) :
    Contractions μ d s t a L P σ (y-x)
      (E + Near.price A (primary μ d s a) (velocity μ d s a L P σ) x y a L) :=
  le_trans (he.step h g hp hxy hu) (add_le_add le_rfl (hA.projection hxy ha _ _ _))

end Critical.LinearFlow.Meter.Trace
