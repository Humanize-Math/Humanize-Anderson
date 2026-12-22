import Critical.TransitArcClockBands

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeBandsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShapeBandsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

variable {β : ℝ}

structure ThinAngular (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SignedJoined μ d t a P s (A/N) (B/N)
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ B
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (line a s)) (vector d t (line a s)) i j) t B B ∨
    |cosine (mean μ (markedEnergy d t a P s)) i j| ≤ ‖a‖*(2*shellPrice B B)


omit [IsProbabilityMeasure μ] in
theorem ThinAngular.bands (h : ThinAngular μ d t a P N A B)
    (hc : R ≤ A)
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ i j, |cosine (mean μ (energy d t a u)) i j| ≤ ‖a‖*R) :
    AngularBounds μ d t a P N A B := by
  refine ⟨h.positive,h.nonnegative,h.joined,h.lowMark,?_,h.marked⟩
  intro s hs i j
  refine Or.inr ((he _ (Ioo_subset_Icc_self hs) i j).trans (mul_le_mul_of_nonneg_left
    (hc.trans ?_) (norm_nonneg _)))
  unfold shellPrice
  linarith only [h.positive,mul_nonneg jetPrice_nonneg h.positive]

end Critical.LinearFlow.Meter
