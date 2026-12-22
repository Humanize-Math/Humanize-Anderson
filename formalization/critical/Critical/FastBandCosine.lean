import Critical.FastColumnMixed

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastBandCosineSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastBandCosineOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {V Y : I → Ω → E₀}

def shell (μ : Measure Ω) (V Y : I → Ω → E₀) (i j : Fin 4) (k : I) :=
  cosine (fun l => ∫ z, point (V l) (Y l) k z ∂μ) i j

theorem cosine_series (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ∀ l, FiniteColumn (V l)) (y : ∀ l, FiniteColumn (Y l)) (hw : Summable w) (i j : Fin 4) :
    HasSum (fun k => w k*shell μ V Y i j k)
      (cosine (mean μ (fun l z => quadratic (harmonics w) (V l z) (Y l z))) i j) := by
  have hh (l) := (v l).point_sum (y l) μ hw
  refine (((hh 0).sub (((hh (direction i j)).add
    (hh (-direction i j))).div_const 2)).div_const unit).congr_fun fun k => ?_
  unfold shell cosine
  ring

theorem cosine_multiple (r : ℝ) (f : I → ℝ) (i j : Fin 4) :
    cosine (fun k => r * f k) i j = r*cosine f i j := by
  unfold cosine
  ring

theorem cosine_difference (f g : I → ℝ) (i j : Fin 4) :
    cosine (fun k => f k-g k) i j = cosine f i j - cosine g i j := by
  unfold cosine
  ring

namespace Safe
variable (h : Safe d t a M)
include h

theorem energy_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    HasSum (fun k => refVelocity t a s k*shell μ (vector d t (line a s))
      (vector d t (line a s)) i j k) (cosine (mean μ (energy d t a s)) i j) :=
  cosine_series μ (h _ hs).column (h _ hs).column
    (velocity_sum h.origin.positive h.origin.small hs) i j

theorem energy_mark_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hp : Mark P)
    (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    HasSum (fun k => 2 * (refVelocity t a s k * shell μ (markedVector d t a P (line a s))
      (vector d t (line a s)) i j k)) (cosine (mean μ (markedEnergy d t a P s)) i j) := by
  let v (k : I) := FiniteColumn.freeze (h.markedMom hp k) hs
  have he := (cosine_series μ v (h _ hs).column
    (velocity_sum h.origin.positive h.origin.small hs) i j).mul_left 2
  let r := connector t a s
  let Q := fun k z => quadratic r (markedVector d t a P (line a s) k z) (vector d t (line a s) k z)
  have he' : mean μ (markedEnergy d t a P s) = fun k => 2 * mean μ Q k := by
    funext k
    unfold mean markedEnergy
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [two_mul,quadratic_swap (connector_symmetric h.origin.positive h.origin.small hs)
      (vector d t (line a s) k z)]
  rw [he',cosine_multiple]
  exact he

end Safe
end Critical.LinearFlow.Meter

