import Critical.TangentDuoMotion
import Critical.TransitArcJetMotion
import Critical.AnnulusPointMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




variable {b : ℝ}
open Tangent.Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)

/-- The same pulse governs the two raw readings, so a change of probability
law at the insertion is unnecessary. -/
theorem direction_switch {j : ℕ} (hj : j < endIndex)
    (h : d.DirectionMoments X hj g H c F) (hr : Regime C N θ)
    (hH : Cubic.Warm.reach N * H ≤ 2*(σ*Real.exp (b*A)))
    (ha : |Shot.factor A (r₀) x.2.1 X| ≤ Real.exp (D₁*A)*σ)
    (he : forward (r₀) x.2.1 X = (0,e,0))
    (hl : l ∈ Set.Ico (indices j) (indices (j+1))) (hl' : l < s.grid.k) :
    d.room.self_of_nhds.RawSwitch hl' (0,e,0) σ b D₁ := by
  let a := Shot.factor A (r₀) x.2.1 X
  refine ⟨_,_,_,_,d.motion (lagged hj) X,a,?_,ha,?_⟩
  · rw [d.motion_off]
    intro i hi
    have hu : i ≤ j := by omega
    exact Nat.lt_succ.mpr ((d.level_le hj.le hu hr).trans hl.1)
  have hc : Cubic.Warm.reach N*H/radiusTime (s.grid.logPoint (l+1))^3/2 ≤
      σ*Real.exp (b*A)/radiusTime (s.grid.logPoint (l+1))^3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
    exact div_le_div_of_nonneg_right hH (pow_nonneg (Alarm.Mass.pos _).le _)
  rw [← he]
  exact ⟨fun p => ((h.2 l hl).1 p).entry.capped.mono hc,
    fun p => ((h.2 l hl).2.1 p).entry.capped.mono hc⟩

/-- Elementary ordered-index cover, also valid when a slab is empty. -/
private theorem short_cover (n : ℕ) {I : ℕ → ℕ} {l : ℕ}
    (h : l ∈ Set.Ico (I 0) (I n)) : ∃ j < n, l ∈ Set.Ico (I j) (I (j+1)) := by
  induction n with
  | zero => exact (lt_irrefl _ (h.1.trans_lt h.2)).elim
  | succ k ih =>
    rcases lt_or_ge l (I k) with hl|hl
    · obtain ⟨i,hi,h'⟩ := ih ⟨h.1,hl⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,h'⟩
    exact ⟨k,Nat.lt_succ_self _,hl,h.2⟩

/-- An estimate on every block suffices, even at grid endpoints where
there are separate pre-insertion and post-insertion observations. -/
theorem early_probes (hr : Regime C N θ) (hθ : θ ≤ η₁)
    (hf : f ≤ c) (hd : F ≤ D₁) (hd' : 0 ≤ D₁)
    (he : forward (r₀) x.2.1 X = (0,e,0)) {Y : ℝ}
    (ha : |Shot.factor A (r₀) x.2.1 X| ≤ Real.exp (Y*A)*σ)
    (hall : ∀ j, ∀ hj : j < endIndex, ∃ H, H ≤ duoScale N σ ∧
      Cubic.Warm.reach N * H ≤ 2*(σ*Real.exp (b*A)) ∧ d.DirectionMoments X hj g H c F) :
    (∀ l ∈ Set.Icc (indices 0) (indices endIndex), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l), y ∈ Set.Icc (rtime 0) (rtime endIndex) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ f D₁) ∧
    ∀ l ∈ Set.Ico (indices 0) (indices endIndex), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b Y := by
  constructor
  · intro l hl hl' t ht ht'
    obtain ⟨j,hj,hsub,hsub'⟩ := d.probe_cover hl ht ht'
    obtain ⟨H,hH,_,h⟩ := hall j hj
    exact d.direction_probe hj h d.fit.positive.le hθ hf hd hd' hH he hsub hl' ht hsub'
  intro l hl hl'
  obtain ⟨j,hj,hsub⟩ := short_cover endIndex (I:=indices) hl
  obtain ⟨H,_,hH,h⟩ := hall j hj
  exact d.direction_switch hj h hr hH ha he hsub hl'

end Board
end Gauge
end Critical.Shield.Method.Vary
