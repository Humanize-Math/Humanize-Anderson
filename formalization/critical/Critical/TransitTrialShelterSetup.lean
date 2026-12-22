import Critical.TransitArcGreenShelterSetup
import Critical.TransitTrialChecks
import Critical.TransitTrialShelterRows
import Critical.TransitTrialShelterMeasure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTrialShelterSetupFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1475000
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

theorem SensorSetup.trial_shelter {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ T : ℕ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.SafeCost → d.Certified →
      (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
      ∀ (hr : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ},
      |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 → ∀ x : TangentV,
      let e := hr.geometry d.fit hg hq
      let p := e.budget hr.ready
      let X := Tangent.Match.trial a b p.g x
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        d.ShelterMeasures hj X (d.request p e.size x X j) T (frozenExponent q m.H K+100+14) := by
  have hw := h.trial_checks hcover hB family hT hh hδ hβ hg hd
  have hv := stopped_survey W φ m hB family
    (by linarith only [h.large,historyExponent_nonneg m] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  let L₁ := frozenExponent q m.H K+100
  have hl₁ : 10 ≤ L₁ := by unfold L₁; linarith only [frozenExponent_nonneg m K]
  have hu : 256*((L₁+14)+2)+1 ≤ 256*((u+1)+2) := by
    unfold L₁
    linarith only [h.large']
  filter_upwards [hw,hv] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro θ M hθ ht
  obtain ⟨n,_,χ,hχ,hv⟩ := hv
  obtain ⟨r,o,hw⟩ := hw θ M hθ
  let D := 4*(r+2)+3
  refine ⟨overhead θ D + (r+13),?_⟩
  obtain ⟨A₀,he⟩ := eventually_atTop.1 (((eventual_margin θ D 1).and green_exponent).and (hv 1))
  filter_upwards [hw,trial_shelter_measure W φ m hB family.profiles hχ
    (overhead θ D + (r+13)) o θ M,retention W φ m B hh,
    sharp_green_moments W φ m B hh (by decide : 0 < (128:ℕ)),count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop A₀]
    with N hw hA hret hY hlen hM he₀
  intro A C w s d hsig hline hP hS hs hc hrow hr hg₁ hq a b ha' hb x e p X j hj
  cases j with
  | zero =>
    intro hzero
    exact False.elim (Nat.not_lt_zero _ hzero)
  | succ j =>
    have ha : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
    have hg' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds hr hg₁ hq ha' hb d.fit.low).2.2
    have hret := hret d ha hg'
    obtain ⟨⟨hprice,hsmall⟩,hv⟩ := he A (he₀.trans d.fit.low)
    let E := d.room.self_of_nhds.frozenCloud (level s N θ (j+1)) n (1+2+2*(4*n))
    have hrep := (hv d hsig hP hS (k:=j+1) hj.le).1
    have hchecks := hw d hsig hline hP hS hg' hr hs hrow hj.le E hg₁ hq ha' hb x
    have hv' := d.trial_request hr hg₁ hq ha' hb x (Nat.le_of_succ_le hj.le)
    have hH := d.request_pos (Z:=e.size) p
      (mul_nonneg hg₁.le (Real.rpow_nonneg (zero_le_one.trans hr.ready.large) _))
      x X (Nat.le_of_succ_le hj.le)
    refine hA d hP hsig hs hc hret hu hj hr hg₁ hq ha' hb x
      (green_radii d.fit hr ht hj.le).2 hrep.cells ?_
    exact d.trial_shelter_rows hj.le hP hr hret hs hc
      ((Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj.le)).trans (hlen d.fit))
      (hM.trans d.fit.low) hl₁ hprice hsmall hH hv'
      (fun i hi hi' => d.nearby_charge hr hg₁ hq x X (Nat.le_of_succ_le hj.le) hi hi') hrep
      (by linarith only [frozenExponent_history m K]) hchecks
      (hY d ha hg' X hv')

end Board
end Gauge
end Critical.Shield.Method.Vary
