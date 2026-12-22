import Critical.TangentSlotPair
import Critical.AlarmTail
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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



namespace Room

variable (h : s.Room w)
local instance slotReachMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotReachBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def Reach (s : Gauge W φ m B A) (j : ℕ) (T : Operator) : Prop :=
  ∀ {x y : UnitTorus} {r : ℝ} {f g : UnitTorusL2}, Inside f x r → Inside g y r →
    r + Real.sqrt (s.grid.t (j+1)) + r < dist x y → ⟪T f,g⟫_ℂ = 0

include h

theorem slot_reach (hj : j < s.grid.k) (z : ℕ → Ω) : Reach s j (s.potentialAt j w z) := by
  intro x y r f g hf hg hxy
  rw [← h.play_current]
  have ht := Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ j) hj)
  exact (Alarm.propagate h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j (Real.sqrt_nonneg _) hj ht _ hf).disjoint hg hxy

theorem reach_limit {T : Operator} {u : ℕ → Input} {z : ℕ → Ω} {z' : ℕ → ℕ → Ω}
    {c : ℕ → ℝ} (hj : j < s.grid.k) (hu : ∀ n, s.Room (u n))
    (ht : weak (fun n => c n • (s.potentialAt j (u n) (z' n) - s.potentialAt j w z)) atTop T) :
    Reach s j T := by
  intro x y r f g hf hg hxy
  refine tendsto_nhds_unique (ht f g) (tendsto_const_nhds.congr fun n => ?_)
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,← Complex.coe_smul,inner_smul_left,inner_sub_left]
  simp [(hu n).slot_reach hj _ hf hg hxy,h.slot_reach hj _ hf hg hxy]

theorem reach_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe j → Reach s j (h.jet v s.surface j z) := by
  obtain ⟨d⟩ := drive_exists hw v
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good j z :=
    (ae_restrict_mem (h.safe_meas hj.le)).mono fun _ hz => h.safe_good hz
  have hd := (ae_restrict_iff' (h.safe_meas hj.le)).mp
    (path_differential v hw s.surface_coupled hj.le hh _ d.tends)
  filter_upwards [hd] with z hz hu
  refine h.reach_limit (z := z) (z' := fun _ => z) (c := fun n => (d.step n)⁻¹) hj d.along ?_
  intro f g
  have hc : Continuous (fun T : Operator => ⟪T f,g⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  exact (hc.tendsto _).comp (hz hu)

theorem reach_noise (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j < s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ d : H, Reach s j (h.jointRate π j z d) := by
  filter_upwards [h.observed π hj.le] with z hz d
  obtain ⟨θ,a,ht,ha,hh⟩ := restricted_path (h.shifts_tape j) (h.measured_tape j)
    (h.observed π hj.le) (h.tape j z) (h.combined π j d)
  exact h.reach_limit hj (fun _ => h) (h.leg hj.le hz ha ht hh).slope

end Room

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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotReachSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotReachBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

open Alarm.OffBall.Collar

local notation "window₀" => A^4*(t₀)


theorem paused_reach (hs : d.DecisionSignals) (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe i →
      Room.Reach s i (d.frozenState ((pause_le s N θ k i).trans hk) X z i) := by
  filter_upwards [(h₀).reach_jet d.room (passing w A (r₀) X) hi,
    (h₀).reach_noise (π₀) hi] with z hz hn hu
  have hh := (pause_le s N θ k i).trans hk
  rw [show d.frozenState hh X z i = (h₀).jet (passing w A (r₀) X) s.surface i z +
    (h₀).jointRate (π₀) i z ((d.motion hh X).perturb.average volume z) from hs.state hi.le hh X z]
  intro x y r f g hf hg he
  rw [ContinuousLinearMap.add_apply,inner_add_left,hz hu hf hg he,hn _ hf hg he,add_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
