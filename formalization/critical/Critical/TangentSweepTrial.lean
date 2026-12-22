import Critical.TransitTestedCell
import Critical.TransitSlotTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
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

open TwoLoop.Return.Difference


def SweepTrial (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let g := w.2.1.2.1
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  let T := d.physicalReadings
  |leading w.2.1| ≤ C ∧ T.Initial p z.size a b ∧ T.Iteration p z.size a b ∧
  ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
    let P := s.scheduled d.fit d.small (le_refl (endIndex))
    let F := P.spectrum (h₀) d.room (r₀) x
    F 0 = 0 → P.varianceRow (h₀) d.room (r₀) x = 0 →
    Tangent.Match.project F = 0 → T.matrix (endIndex) x = 0

theorem sweep_trial {a b c F c₀ D₀ : ℝ} {n r : ℕ}
    (hC : 1 ≤ C) (hθ : θ ≤ 1/5000000000) (hr : 2 ≤ θ*r)
    (hplate : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hf : Matched (d.physicalReadings.m 0) (d.physicalReadings.b 0) C
      (leading w.2.1) N w.2.1.2.1 a b)
    (ha : |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1)^2)
    (hd : StripPrices W φ m B J C N n r) (hslot : d.SlotPrices (J:=J) C n r)
    (hhot : d.HotPrices (J:=J) C n r) (hs : d.SafeCost) (hcert : d.Certified)
    (hp : d.Pulses) (hsound : d.Sound n r) (harc : d.ArcPrices (2*historyExponent m+60))
    (hc : Room.Collected W φ m B J R D₀ c₀ N) (hD : 1 ≤ D₀)
    (hn : 100 ≤ Real.log N) (hroom : PulseRoom W φ m B N) (hrot : Rotates W φ m B N)
    (hready : ReadySwitch s) (hmv : MovingProbes m) (hw : w.2.1.2.1 ≤ 1)
    (hN : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N)
    (hpt : PointRoom N) (hcharge : Reading.charge ≤ C)
    (hx : InRange q N B θ (min c c₀) (max F D₀))
    (hu : FlightRates W φ m B J R N C) (he : SlopeReady W φ m B J R N C d.small)
    (ht : d.SlotTrials n r h hg hq a b c F) : d.SweepTrial h hg hq a b := by
  have hp' : d.PulseTrials h hg hq a b (min c c₀) (max F D₀) := by
    intro hs' z p x X j hj H
    obtain ⟨h₁,h₂⟩ := ht x j hj
    have hbase := hslot hcert hs' hplate harc h hg hq hf.small hf.slope x hj c F h₁
    have hh := hhot hcert hs' hplate h hg hq hf.small hf.slope x hj c F hbase
    have hh' := hd d hθ hr hsound hs' hp hplate h hg hq hf.small ha hf.slope x hj c F hh
    exact ⟨hh'.rotated hc hD hn hplate hy hroom hp,h₂⟩
  have hθ' : θ ≤ 1/400000 := by linarith only [hθ]
  have hmix := hp'.route hrot hroom (by linarith only [s.pos,hplate.1]) hp hx hs hready
    hf.small hf.slope hmv hw hplate hy hθ' hN hpt hcharge
  have hlocal := hmix.localPasses hmv hplate hy hθ' hN
  let e := d.price d.cumulant d.fourth
  obtain ⟨hv,hy'⟩ := hu d hplate hy hg
  have hh := he s d.room hplate hy h d.fit hg hq e a b hf ha (hy' a b ha hf.slope)
  have hi := Passes.iteration h hg hq hC (fun X => d.valid_mean X 0 (Nat.zero_le _)) hv hlocal.passes
  have hl := (leading_le hplate.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hplate s.pos.le).1)).2.trans hC
  refine ⟨hl,hh,hi,?_⟩
  intro ρ x p F h₀' h₁' h₂'
  exact (s.vanish d.fit d.small d.room e x).mpr ⟨h₀',h₁',h₂'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
