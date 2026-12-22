import PaperAlignment.CommonSegmentConnected
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentJoinedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentJoinedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

/-- Only three nonzero-frequency centered tests are used in a
change of reference. The two orientations of a mixed pair agree. -/
def SegmentJoined (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (s A B : ℝ) : Prop :=
  let v := vector d t (segmentAt a m s) 0
  let T := markedVector d t a P (segmentAt a m s) 0
  let Y := ordinary d t (segmentAt a m s) 0
  JetCost μ Y v v t A ∧ JetCost μ Y T v t B ∧
    JetCost μ (tangentEntry d t a P (segmentAt a m s) 0) v v t B

theorem JetCost.segment_connector_bound (h : JetCost μ X F G t A) (hx : MemLp X 2 μ)
    (f : FiniteColumn F) (g : FiniteColumn G)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hA : 0 ≤ A) (hs : s ∈ Icc (0:ℝ) 1) :
    |cov μ (fun z => quadratic (segmentConnector t a m s) (F z) (G z)) X| ≤
      jetPrice*‖a-m‖*A := by
  rw [cov_swap,← norm_neg (a-m)]
  exact h.bound hx f g ht hu (segment_norm ha hm hs) hA (-(a-m))

theorem SegmentSafe.joined (h : SegmentSafe d t a m M) (hp : Mark P) (hu : t ≤ 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : SegmentJoined μ d t a m P s A B) :
    |2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ 2*(jetPrice*‖a-m‖*A) ∧
    |2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0)| +
      |2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)| ≤
        6*(jetPrice*‖a-m‖*B) := by
  let f := (h _ hs).column 0
  let g := FiniteColumn.freeze (h.markedMom hp 0) hs
  have hh := h.origin.positive
  have ha := h.origin.small
  have hm := h.endPoint.small
  have he := (h _ hs).ordinary_mem (μ := μ) 0
  have hd := (h.tangentMom hp 0).memLp (μ := μ) hs
  have h₁ := hc.1.segment_connector_bound he f f hh hu ha hm hA hs
  have h₂ := hc.2.1.segment_connector_bound he g f hh hu ha hm hB hs
  have h₃ := hc.2.2.segment_connector_bound hd f f hh hu ha hm hB hs
  let U := fun z => quadratic (segmentConnector t a m s) (markedVector d t a P (segmentAt a m s) 0 z)
    (vector d t (segmentAt a m s) 0 z)
  have he' : segmentMarkedEnergy d t a m P s 0 = fun z => 2 * U z := by
    funext z
    rw [segmentMarkedEnergy,two_mul,quadratic_swap (segment_connector_symmetric hh ha hm hs)
      (vector d t (segmentAt a m s) 0 z)]
  rw [he',cov_scale_left]
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  unfold U segmentEnergy
  linarith only [h₂,h₃]

/-- A Gaussian change of velocity preserves the derivative of the covariance.
The two terms in its product rule need not be invariant separately. -/
def SegmentSignedJoined (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (s A B : ℝ) : Prop :=
  SegmentJoined μ d t a m P s A B ∨
    (|2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ 2*(jetPrice*‖a-m‖*A) ∧
     |2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) +
       2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)| ≤
         6*(jetPrice*‖a-m‖*B))

theorem SegmentSafe.signed_joined (h : SegmentSafe d t a m M) (hp : Mark P) (hu : t ≤ 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : SegmentSignedJoined μ d t a m P s A B) :
    |2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ 2*(jetPrice*‖a-m‖*A) ∧
    |2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) +
      2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)| ≤
        6*(jetPrice*‖a-m‖*B) := by
  rcases hc with hc|hc
  · have hb := h.joined hp hu hs hA hB hc
    exact ⟨hb.1,(abs_add_le _ _).trans hb.2⟩
  exact hc

end Critical.LinearFlow.Meter
