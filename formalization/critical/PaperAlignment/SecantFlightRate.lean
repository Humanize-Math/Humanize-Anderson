import PaperAlignment.SecantFlightPoint
import PaperAlignment.SecantAssembly

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance secantFlightRateSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance secantFlightRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

variable {b v : ℝ}


open Coordinates
variable {b₀ v₀ δ K C β : ℝ} {w₀ : Fast}

variable {m : Coordinates.Kinetic}

theorem SegmentCumulants.flight_rate
    (h : SegmentCumulants μ D N W ξ t x m d (moved d t a P x))
    (h₀ : AtAnchor (N • tangent (reading μ N t d x) (measuredShift μ N t a d P x))
      w₀ W (K/2) N (N^(-δ))) (hs : SegmentSafe d t x m M) (ha : Secure d t a M)
    (hp : Mark P) (hc : Control D C) (hN : 1 ≤ N) (hw : 0 ≤ W)
    (hξ : 2*ξ+δ ≤ ε) (hm : ‖x-m‖ ≤ 2*N^(-ε)) (hk : 0 < K) (hδ : 0 < δ) :
    ‖N • tangent (reading μ N t d m) (measuredShift μ N t a d P m) - w₀‖ ≤
      GridLine.lineCost C D (K/2)*N^(-δ)*W := by
  have he := h.change hs (ha.transport_reference hs.origin hp) (zero_lt_one.trans_le hN)
  rw [← hs.origin.reference_shift hs.endPoint P a,← hs.origin.reference_shift hs.origin P a] at he
  rw [norm_sub_rev] at hm
  exact he.linear hc hN hw hξ hm (half_pos hk) hδ h₀

end Critical.LinearFlow.Meter
