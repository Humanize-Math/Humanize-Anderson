import Critical.TransitArcGreenShelterAlarm
import Critical.TransitArcGreenShelterRows
import Critical.TransitArcGreenVerifyRows
import Critical.TransitArcGreenPrefix
import Critical.TangentDuoViews
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterSetupFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Shot.Backheat Room Even.Pieces

theorem SensorSetup.shelter_measures {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ T : ℕ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → w ∈ Plate β J A → -w.1 ≤ 2*A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ →
      (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.ShelterMeasures hj X H T (frozenExponent q m.H K+100+14) := by
  have hw := h.green_checks hcover hB family hT hh hδ hβ hg hd
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  let L₁ := frozenExponent q m.H K+100
  have hl₁ : 10 ≤ L₁ := by unfold L₁; linarith only [frozenExponent_nonneg m K]
  have hu : 256*((L₁+14)+2)+1 ≤ 256*((u+1)+2) := by
    unfold L₁
    linarith only [h.large']
  filter_upwards [hw,hs,hv] with R hw hs hv
  filter_upwards [hw,hs,hv] with J hw hs hv
  intro θ M hθ ht
  obtain ⟨χ,_,_,_,_,hχ,_,_,_,hv⟩ := hv θ M hθ
  obtain ⟨r,o,hw⟩ := hw θ M hθ
  let D := 4*(r+2)+3
  refine ⟨overhead θ D + (r+13),?_⟩
  obtain ⟨A₀,he⟩ := eventually_atTop.1 ((eventual_margin θ D 1).and green_exponent)
  filter_upwards [hw,hs,hv,shelter_measure W φ m hB family.profiles hχ
    (overhead θ D + (r+13)) o θ M,retention W φ m B hh,
    sharp_green_moments W φ m B hh (by decide : 0 < (128:ℕ)),count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop A₀]
    with N hw hs hv hA hret hY hlen hM he₀
  intro A C w s d hsig hline hP hL₀ hS hq hg' hr hrow X H hX j hj
  cases j with
  | zero =>
    intro hzero
    exact False.elim (Nat.not_lt_zero _ hzero)
  | succ j =>
    have ha : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
    obtain ⟨hs,hc,_⟩ := hs d hP hL₀ hS hq
    have hret := hret d ha hg'
    obtain ⟨E,hrep,_⟩ := hv d hsig hline hs hc hP hS hg' hr hX j hj.le
    have hchecks := hw d hsig hline hP hS hg' hr hs hX hrow hj.le E
    obtain ⟨hprice,hsmall⟩ := he A (he₀.trans d.fit.low)
    refine hA d hP hsig hs hc hret hr hg' hX hu hj (green_radii d.fit hr ht hj.le).2
      hrep.cells ?_
    exact d.shelter_rows hj.le hP hr hret hs hc
      ((Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj.le)).trans (hlen d.fit))
      (hM.trans d.fit.low) hl₁ hprice hsmall hX hrep
      (by linarith only [frozenExponent_history m K]) hchecks
      (hY d ha hg' X hX.velocity)

end Board
end Gauge
end Critical.Shield.Method.Vary
