import Critical.TangentThermalSeedWindow
import Critical.TangentThermalSeedRelease
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSeedPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


open Shot.Backheat Room

def HotMoments (n r : ℕ) (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  d.LocalTests X hj g H c d' ∧ match j with
    | 0 => True
    | i+1 => 2*n*r ≤ i → d.LateStrip X hj n r H

def Certified : Prop :=
  ∀ i, ∀ hi : i ≤ endIndex, d.Calibrated hi

def HotPrices (C : ℝ) (n r : ℕ) : Prop :=
  d.Certified → d.SafeCost → w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < endIndex,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, d.HotMoments n r X hj p.g H c F → d.StripMoments n r X hj p.g H c F

theorem hot_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (n r : ℕ) (θ M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.HotPrices (J:=J) C n r := by
  let o := initialWidth (2*n*r)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((initial_supply W φ m hB hp o θ M).and (early_budget β o))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B)] with N hN hR
  intro A C J w s d hc hs hP h hg hq a b ha hb' x j hj z p X H c F hf
  by_cases hk : 2*n*r < j
  · exact ⟨hf.1,by cases j with
       | zero => trivial
       | succ i => exact hf.2 (by omega)⟩
  refine ⟨hf.1,?_⟩
  cases j with
  | zero => trivial
  | succ i =>
    have hi : i < 2*n*r := Nat.lt_of_succ_le (le_of_not_gt hk)
    have hH : 0 ≤ H := by
      refine d.request_pos p ?_ x X hj.le
      have hn := zero_lt_one.trans_le h.ready.large
      change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
      positivity
    obtain ⟨hm,hk'⟩ := h₀' A (hN.trans d.fit.low)
    intro l hl t hx hu h₁ u
    have hu' := d.early_interval h hj hi (hR.trans d.fit.low) hl.2 hx hu
    have he := hl.2.trans_lt (d.level_open hj)
    have hU := hm d hP hj hl.1 he hu' hs (fun j _ => hc j) h hg hq ha hb' x
    let V := d.supplied X (lagged hj) l
    let a := d.room.self_of_nhds.contact h₁ hx
    have hp : a.S ≤ 1 := d.room.self_of_nhds.observation_time h₁ hx
    have htime : a.S = radiusTime t := by
      change RealAxis.HeatSymbol.time (-t) = _
      rw [RealAxis.HeatSymbol.time,neg_neg]
      rfl
    have hbound : radiusTime t ≤ A^o*s.startTime := by
      rw [s.grid.start] at hu'
      have hR : RealAxis.HeatSymbol.time (-t) ≤
          RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
        rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) 2
      rw [s.grid.logPoint_time,min_eq_left he,RealAxis.HeatSymbol.time,neg_neg] at hR
      exact hR.trans hu'
    refine ⟨fun _ => ?_,fun hn => False.elim (not_le_of_gt hi hn)⟩
    have hMark := release_supply a hp V u hU
    rw [htime] at hMark
    exact (hMark.mono (hk' s.startTime_pos (Alarm.Mass.pos t) hH hbound)).mono_measure
      (Measure.restrict_mono Set.diff_subset le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
