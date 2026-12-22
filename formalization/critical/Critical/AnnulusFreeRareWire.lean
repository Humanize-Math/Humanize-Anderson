import Critical.AnnulusFreeRareDistant

import Critical.AnnulusFreeRareBuckle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareWireFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareWireSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareWireBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareWireVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


/-- The nonlocal term after moving the phase. -/
def RemoteShift (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      v.LongRange ((ν₀).restrict ((h₀).safe (level s N θ (j+1))))
        (fun z => d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)) M H

theorem rare_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hd : DecisionJets W φ m B) (θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ →
      d.RowBudget → d.Retention → 100 ≤ Real.log N → cellPrice N M ≤ N → M*Real.log N ≤ N →
      (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {H : ℝ},
      d.Higher X 256 H (historyExponent m+52) →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        Shot.factor A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≤ Real.exp (8*A)*H) →
      4*N^260 ≤ Real.exp N → d.MiddleReports hj X H → d.RemoteShift hj X H → d.OuterTests hj X H := by

  filter_upwards [outer_rows W φ m B hL hd θ,scheduled_distant W φ m B hL 40,
    eventually_ge_atTop (64:ℝ)] with N hp hd' hn A M J C w s d hs hw hv hg hq hr hℓ hc hl hμ
      j hj X H hh hf hσ hbig hm hrem
  have ha := hn.trans d.fit.low
  have ho : (Tangent.Radii.order N A θ j : ℝ) ≤ Real.exp (2*A) :=
    (d.fit.order_high hℓ hj).trans (Real.exp_le_exp.mpr (by linarith only [ha]))
  have h₂ : d.WindowDistant hj X :=
    hd' d hs ((by linarith only [ha] : A/2 ≤ A).trans hw.1) hv hg hj.le X
  refine hp d hs hw hv hg hq hr hℓ hc hl hμ hj hh hf hσ ?_
  intro h'
  letI := d.slice_pos hj
  filter_upwards [hrem h'] with t ht
  exact ⟨fun i => d.belt_small hj h' t i hq hr hh hf hn hc ho hbig hμ h₂ hσ hm, ht⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
