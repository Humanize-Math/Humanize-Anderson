import PaperAlignment.CommonSegmentPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentLegSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

open RealAxis
variable {η Z K : ℝ} {a₀ : HeatSymbol} {b₀ : Seed.Cover (Real.sqrt t)}

structure SegmentSplitMoments (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Seed.Cover w)
    (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ)
    (Q : Ω → Op) (U J : Op) (ρ σ : ℝ) : Prop where
  screen : SplitScreen U J (segmentConnector t a m s)
  plain : SplitBound μ b (refSum t (segmentAt a m s) 0) (fun _ => e₀)
    (fun z => U (vector d t (segmentAt a m s) 0 z)) ρ
  balance : ∃ η : ℝ, 1 ≤ η ∧
    SplitBound μ b 1 (fun z => U (vector d t (segmentAt a m s) 0 z))
      (fun z => J (U (vector d t (segmentAt a m s) 0 z))) (‖a-m‖*(ρ/η)) ∧
    SplitBound μ b ((refSum t (segmentAt a m s) 0)^2) (fun _ => e₀)
      (fun z => U (Q z e₀)) (σ*(η*ρ))
  cross : SplitBound μ b 2 (fun z => U (vector d t (segmentAt a m s) 0 z))
    (fun z => J (U (Meter.marked e₀ (refSum t (segmentAt a m s) 0) (Q z)))) (‖a-m‖*(σ*ρ))

theorem SegmentSplitMoments.variances (h : SegmentSplitMoments μ b d t a m s G U R ρ σ)
    (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ ρ) (hs : 0 ≤ σ) :
    SegmentPinVariances μ d t a m s G ρ σ := by
  obtain ⟨η,hη,hq,hm⟩ := h.balance
  have hp := zero_lt_one.trans_le hη
  refine ⟨h.plain.spread hw hu hr ?_,⟨η,hη,hq.spread hw hu (by positivity) ?_,
    hm.spread hw hu (by positivity) ?_⟩,h.cross.spread hw hu (by positivity) ?_⟩
  · intro z
    rw [← h.screen.zero]
    exact low_vector e₀ ((torusOperatorMode_orthonormal 1).norm_eq_one 0)
      (refSum t (segmentAt a m s) 0) (reaction d t (segmentAt a m s) z)
  · intro z
    rw [one_mul,← h.screen.pair]
    rfl
  · intro z
    rw [← h.screen.zero]
    rfl
  · intro z
    rw [← h.screen.pair]
    rfl

theorem segment_strip_connector (a₀ : HeatSymbol) (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    SplitScreen (stripHeat a₀ t) (stripJet a₀ t (segmentAt a m s) (-(a-m))) (segmentConnector t a m s) :=
  strip_screen a₀ ht (segment_norm ha hm hs) (-(a-m))

structure SegmentThermalLegs (ν : ProbabilityMeasure Ω) (a₀ : HeatSymbol) (b : Seed.Cover (Real.sqrt t))
    (d : Modes.Sample Ω) (a m : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op)
    (η σ K D κ : ℝ) : Prop where
  plain : Legs ν b (fun _ => e₀) (smoothColumn a₀ d t (segmentAt a m s))
    (16*t) (t*K*η⁻¹) D κ
  quadratic : Legs ν b (smoothColumn a₀ d t (segmentAt a m s)) (smoothEnergy a₀ d t (segmentAt a m s) (-(a-m)))
    (t*K*η⁻¹) (K*‖a-m‖*η⁻¹) D κ
  marked : Legs ν b (fun _ => e₀) (fun z => stripHeat a₀ t (Q z e₀))
    (16*t) (t^2*K*σ) D κ
  cross : Legs ν b (smoothColumn a₀ d t (segmentAt a m s)) (smoothCross a₀ t (segmentAt a m s) (-(a-m)) Q)
    (t*K*η⁻¹) (K*‖a-m‖*σ) D κ

theorem SegmentThermalLegs.moments (h : SegmentThermalLegs ν a₀ b₀ d a m s G η σ K D₀ κ)
    (hh : LegPrices K D₀ κ Z) (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8)
    (hs : s ∈ Icc (0:ℝ) 1) (hz : 0 ≤ Z) (hn : 1 ≤ η) (hσ : 0 ≤ σ) :
    SegmentSplitMoments μ₀ b₀ d t a m s G (stripHeat a₀ t) (stripJet a₀ t (segmentAt a m s) (-(a-m))) (Z/η) σ := by
  have hn' := zero_lt_one.trans_le hn
  have he := inv_nonneg.mpr hn'.le
  obtain ⟨hp,hp'⟩ := shape_zero ht hu (segment_norm ha hm hs)
  refine ⟨segment_strip_connector a₀ ht ha hm hs,
    hh.bound ht h.plain (leg_plain ht hh.size hp hp' he) (le_of_eq (by ring)) he hz,
    ⟨η,hn,?_,?_⟩,?_⟩
  · exact hh.bound ht h.quadratic
      (leg_product ht hh.size he he (norm_nonneg (a-m)) (by norm_num : |(1:ℝ)| ≤ 2))
      (le_of_eq (by ring)) (by positivity) hz
  · exact hh.bound ht h.marked (leg_marked ht hh.size hp hp' hσ)
      (by rw [mul_div_cancel₀ _ hn'.ne']) hσ hz
  · exact hh.bound ht h.cross
      (leg_product ht hh.size he hσ (norm_nonneg (a-m)) (by norm_num : |(2:ℝ)| ≤ 2))
      (le_of_eq (by ring)) (by positivity) hz

end Critical.LinearFlow.Meter
