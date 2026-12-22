import Critical.TangentThermalDelivery
import Critical.TangentThermalRaw
import Critical.TangentThermalOpening
import Critical.AnnulusHeatFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalRootFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Tangent.Origin

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem release_early {p n : ℕ} {S : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℂ} {M : ℝ}
    (h : Capped ((ν₀).restrict S) n Y M) (hs : MeasurableSet S) (hp : p ≤ n) :
    Capped (ν₀) p (S.indicator Y) M := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨S.indicator f,(hf.indicator hs).limit hp,?_⟩
  filter_upwards [(ae_restrict_iff' hs).mp he] with z hz
  by_cases hu : z ∈ S
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu]
    exact hz hu
  rw [Set.indicator_of_not_mem hu,Set.indicator_of_not_mem hu,norm_zero]


theorem response_empty (X : TangentV) (l : ℕ) (z : ℕ → Ω) :
    (d.motion (Nat.zero_le (endIndex)) X).response l z = 0 := by
  let v := d.motion (Nat.zero_le (endIndex)) X
  have he : v.perturb.average (v.offset : Measure UnitTorus) z = 0 := by
    unfold Tangent.Motion.average
    have hh : (fun t => v.perturb.raw t z) = fun _ => 0 :=
      funext fun t => d.motion_first X t z
    rw [hh,integral_zero]
  let last := s.grid.firstFace (-Critical.Budget.a*A)
  change (h₀).jointRate (coord (last+1)) l z
    (v.perturb.average (v.offset : Measure UnitTorus) z) = 0
  rw [he,map_zero]

theorem first_raw {l : ℕ} (p : s.Optic y l) (X : TangentV) (u : Ends) :
    d.testedMark X (Nat.zero_le (endIndex)) p.bound p.arc u =
      ((h₀).safe l).indicator (p.raw (h₀) (r₀) X u) := by
  funext z
  by_cases hz : z ∈ (h₀).safe l
  · simp only [testedMark,Shot.keptMark,Set.indicator_of_mem hz,response_empty,smul_zero,
      sub_zero,Optic.raw]
  simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hz]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem early_steps (h : Regime C N θ) {l : ℕ} (hl : l ≤ indices 1)
    (hj : 0 < endIndex) (hu : y ∈ Icc (rtime 0) (rtime 1))
    (hk : 2*Real.exp 1*(N^θ)^2 ≤ root N) :
    l < s.grid.k ∧ Optic.Onset N A θ y := by
  have hs : indices 1 < s.grid.k := by
    have he : rtime 1 < s.grid.logPoint s.grid.k := by
      have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
      rw [hh]
      apply (Real.log_lt_iff_lt_exp (d.fit.pos hj)).mpr
      refine (d.fit.brackets hj).2.trans_lt (Real.exp_lt_exp.mpr ?_)
      unfold Tangent.Radii.phase
      refine (sub_le_self _
        (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) d.fit.width.le)).trans_lt ?_
      linarith only [s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
    have hm := s.scheduled d.fit d.small hj
    exact lt_of_le_of_ne hm.bound fun h' => by
      have ha : s.grid.logPoint (indices 1) ≤ rtime 1 := hm.arc.1
      rw [h'] at ha
      exact not_le.mpr he ha
  have h₀' := d.fit.pos (Nat.zero_le (endIndex))
  refine ⟨hl.trans_lt hs,d.fit,(Real.log_le_iff_le_exp h₀').mp hu.1,?_,hk⟩
  exact ((Real.le_log_iff_exp_le (d.fit.pos hj)).mp hu.2).trans
    ((div_le_iff₀ h₀').mp (h.bounds d.fit hj).2.2)

theorem initial_size (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    Readings.size (w.2.1.2.1/(root N)^2) x ≤ d.request p z.size x X 0 := by
  intro z p
  have hh := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans hh
  rw [div_eq_mul_inv,Tangent.Origin.square (zero_lt_one.trans d.fit.positive),request,p.origin,one_mul]
  exact le_add_of_nonneg_right hp

end Board
end Gauge
end Critical.Shield.Method.Vary

