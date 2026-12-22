import Critical.FastColumnWindow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcClockLowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcClockLowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}


open Trajectory.Body
variable {k : I} {β : ℝ}

theorem Switched.price (h : Switched i j k) (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) :
    t*refSum t x k ≤ 256 := by
  have hf : frequency k ≤ 128 := by
    rcases h with rfl|rfl
    · exact direction_bound i j
    change squareSum (periodicFrequency 1 (-(direction i j))) ≤ 128
    simpa only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
      mul_neg,neg_sq] using direction_bound i j
  have hz := (cube (0,0,x) hx).bound (by norm_num) k
  change |refSymbol x k - massiveFrequency 1 k| ≤ _ at hz
  have hh : refSymbol x k ≤ 255 := by
    linarith only [(abs_le.mp hz).2,hf,show massiveFrequency 1 k = 1+frequency k from rfl]
  have hc : t*refShift t x k ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht (refSymbol_pos hx k)).trans_eq
      (one_div _).symm)
  rw [refSum,mul_add]
  linarith only [hc,hh,mul_le_of_le_one_left (refSymbol_pos hx k).le hu]

def lowPrice (β : ℝ) := 256^2/(β/2)+256

theorem Switched.mean_le (h : Switched i j k) (hu : t ≤ 1)
    (hs : Secure d t x (t/(β/2))) (hb : 0 < β) :
    t*|mean μ (ordinary d t x) k| ≤ lowPrice β := by
  have ht := hs.positive
  have hp := refSum_pos ht hs.small k
  let p := refSum t x k
  have hm : |mean μ (ordinary d t x) k| ≤ p^2*(t/(β/2)) + p := by
    rw [mean,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=p^2*(t/(β/2)) + p) ?_).trans_eq ?_
    · filter_upwards with z
      rw [Real.norm_eq_abs,ordinary,diagonal]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_pos hp).le)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one k)
        _).trans (hs.solve z).2) (sq_nonneg _)
    simp
  have hh := h.price ht hu hs.small
  refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
  rw [lowPrice,show t*(p^2*(t/(β/2))+p) = (t*p)^2/(β/2)+t*p by ring]
  exact add_le_add (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos ht hp).le hh 2) (half_pos hb).le) hh

end Critical.LinearFlow.Meter
