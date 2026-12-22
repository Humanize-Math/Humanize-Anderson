import PaperAlignment.SecantFlightMargin
import PaperAlignment.SecantScalarBands

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance secantFlightPointSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance secantFlightPointOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

variable {b v : ℝ}


open Coordinates
variable {b₀ v₀ δ K C β : ℝ} {w₀ : Fast}

variable {m : Coordinates.Kinetic}
theorem SegmentFlightMargin.point (h : SegmentFlightMargin β D H N δ ξ ε)
    (f : Flight N W H δ x L w₀ b v b₀ v₀)
    (hn : 1 ≤ N) (hw : 0 < W) (hd : 0 ≤ δ)
    (hx : ‖x‖ ≤ 2*N^(-(1/2:ℝ))) (hm : ‖x-m‖ ≤ 2*N^(-ε))
    (g : SegmentSafe d t x m M) (p : Mark (moved d t a P x))
    (hf : ScalarFinish μ d t x L (moved d t a P x) W N b v (N^(-(2*δ))) (capacity H))
    (hb : SegmentBandBounds μ d t x m (moved d t a P x) N (max (N^ξ) (lowPrice β)) (N^(2*ξ)*(W/N)))
    (hc : Control D C) (hk : capacity H ≤ K/2) (hp : C*(1+capacity H) ≤ K/2) :
    SegmentCumulants μ D N W ξ t x m d (moved d t a P x) ∧
    AtAnchor (N • tangent (reading μ N t d x) (measuredShift μ N t a d P x))
      w₀ W (K/2) N (N^(-δ)) := by
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨h₁,h₂,h₃⟩ := h.bounds f hx hm
  rw [max_eq_left h.low] at hb
  obtain ⟨hm,he⟩ := hb.scalar g p hn' hw hf (mul_le_mul_of_nonneg_right h.major (by positivity))
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.major (by positivity)) (by positivity))) h.high h₁ h₂ h₃
  rw [g.origin.reference_shift g.origin P a]
  exact ⟨hm,f.anchor hn hd hw.le he hc hk hp⟩

end Critical.LinearFlow.Meter
