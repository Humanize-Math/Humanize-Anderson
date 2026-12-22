import Critical.TangentThermalTrack
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def supplied (X : TangentV) {j : ℕ} (hj : j ≤ endIndex) (l : ℕ) :=
  let v := forward (r₀) w.2.1.2.1 X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  (h₀).correctedJet ((d.motion hj X).response l) c l v

/-- After the free part of restart the price is confined to the three
terms carrying an activation or a change of the calibration velocity. -/
structure Additions (X : TangentV) (hj : j+1 < endIndex)
    {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (p : Ends) (B : ℝ) : Prop where
  left : Capped ((ν₀).restrict ((h₀).safe l)) 8
    (Shot.onLeft ((h₀).contact hl ht) (d.site (j:=j) (by omega))
      (d.current (j:=j) (k:=j) (by omega) (by omega) X) p) (B/16)
  right : Capped ((ν₀).restrict ((h₀).safe l)) 8
    (Shot.onRight ((h₀).contact hl ht) (d.site (j:=j) (by omega))
      (d.current (j:=j) (k:=j) (by omega) (by omega) X) p) (B/16)
  change : Capped ((ν₀).restrict ((h₀).safe l)) 8
    (Shot.changeJet ((h₀).contact hl ht) (d.force (j:=j) (k:=j) (by omega) (by omega) X)
      (d.supplied X (lagged hj) l) p) (B/16)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem release {p n : ℕ} {S : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℂ} {M : ℝ}
    (h : Capped ((ν₀).restrict S) n Y M) (hs : MeasurableSet S) (hp : p ≤ n) :
    Capped (ν₀) p (S.indicator Y) M := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨S.indicator f,(hf.indicator hs).limit hp,?_⟩
  filter_upwards [(ae_restrict_iff' hs).mp he] with z hz
  by_cases hu : z ∈ S
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu]
    exact hz hu
  rw [Set.indicator_of_not_mem hu,Set.indicator_of_not_mem hu,norm_zero]

variable {d}
theorem Additions.entry {hj : j+1 < endIndex} {l : ℕ} {hl : l ≤ s.grid.k}
    {t : ℝ} {ht : t ∈ s.grid.arc l} {p : Ends} (hk : level s N θ j ≤ l)
    (h : d.Additions X hj hl ht p (Cubic.Warm.reach N*H/(radiusTime t)^3))
    (hA : d.Allow X hj H) (he : t ∈ Icc (rtime (j+1)) (rtime (j+2))) :
    Capped (ν₀) 8 (d.testedMark X (lagged hj) hl ht p)
      (Cubic.Warm.reach N*H/(radiusTime t)^3/4) := by
  let a := (h₀).contact hl ht
  have hi : j ≤ endIndex := by omega
  let b := d.site hi
  let v := forward (r₀) w.2.1.2.1 X
  have hm := (h₀).safe_meas hl
  have hs := release ((hA hl ht he p).mono_measure (Measure.restrict_mono
    (Shot.later_safe (h₀) hk) le_rfl)) hm (by decide : 8 ≤ 128)
  have heq : d.testedMark X (lagged hj) hl ht p = fun z =>
      (((h₀).safe l).indicator (d.stamp hi X a p) z -
        ((h₀).safe l).indicator (Shot.onLeft a b (d.current hi hi X) p) z -
        ((h₀).safe l).indicator (Shot.onRight a b (d.current hi hi X) p) z -
        ((h₀).safe l).indicator (Shot.changeJet a (d.force hi hi X) (d.supplied X (lagged hj) l) p) z) := by
    funext z
    by_cases hz : z ∈ (h₀).safe l
    · simp only [testedMark,Shot.keptMark,Set.indicator_of_mem hz]
      exact Shot.marked_replay a b (a.principal.trans b.principal.symm) v.2.1 (d.force hi hi X) (d.supplied X (lagged hj) l) p
        (d.current hi hi X) (d.current_eq hi hi X z)
    simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hz,sub_zero]
  rw [heq]
  refine (((hs.sub (release h.left hm le_rfl) (by decide)).sub
    (release h.right hm le_rfl) (by decide)).sub (release h.change hm le_rfl) (by decide)).mono ?_
  exact le_of_eq (by ring)
end Board
end Gauge
end Critical.Shield.Method.Vary
