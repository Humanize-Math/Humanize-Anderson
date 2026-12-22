import PaperAlignment.ShapeSolvePlate
import PaperAlignment.ShapeMeanControl
import PaperAlignment.ShapeAlarmTrusted
import Critical.TangentFlowPulseSupply

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance solveSupplyLow : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

namespace MeanPath


theorem segment_low_peel  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J κ : ℝ, 
      ∃ e : TailRange, e.z ≤ 1 ∧ SegmentPeelControl W φ χ q m L B J κ (rateAt l) e := by
  obtain ⟨D,_,h⟩ := segment_uniform_pair_step W φ χ m L b.profiles b.moving hb
    (segment_mass W φ χ m L B b.profiles b.moving)
  filter_upwards [eventually_ge_atTop D] with l hD

  intro J κ
  obtain ⟨c,hc,he⟩ := PointCut.segment_complete_from W φ χ m L B J κ (rateAt l)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.segment_small_from W φ χ m L B J κ e b.profiles b.moving hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.segment_control_from (segment_first W φ χ m L J κ _ b.profiles b.moving hb hu)
    hp (h J κ _ e (hD.trans (le_max_right _ _)) hu)
  exact ⟨e,hu,ht⟩

end MeanPath

end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulseSupply : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Scan

theorem segment_supply_cold (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M)) {R : ℝ} (hR : 0 < R) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), PlateEntries W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J R C N := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk

  obtain ⟨l,h⟩ := (MeanPath.segment_low_peel W φ ψ m 2 (by norm_num) d hB hT).exists
  obtain ⟨e,hz,hp⟩ := h (2*J) (21*R)
  exact segment_plate_entries hp hz d.moving d.profiles hu hJ hR (by linarith only [hR]) hg
    (MeanPath.segment_trusted (by norm_num) hB d hh hK hm hk' hT hp)
end Room
end Gauge
end Critical.Shield.Method.Vary
end
