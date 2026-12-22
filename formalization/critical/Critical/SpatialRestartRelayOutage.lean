import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayShelter
import Critical.SpatialRestartRelayClosure
import Critical.TangentSlotNearSchedule
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayOutageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayOutageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayOutageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


def relayCalm (j : ℕ) (x : UnitTorus) :=
  (h₀).safe (indices j) ∩
    {z | Rest (h₀) (nearFace s N θ j) (indices j) x (A^3*rad j) z}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem relayCalm_meas (hj : j ≤ endIndex) (x : UnitTorus) :
    MeasurableSet (d.relayCalm j x) :=
  ((h₀).safe_meas (s.scheduled d.fit d.small hj).bound).inter (rest_event _ _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem relay_rare_scale (h : Regime C N θ) (hj : j < endIndex)
    (hA : startFactor B ≤ A) :
    (rad j)^2 ≤ A^(4*(pdepth θ 32+2)+5+1)*s.grid.t (nearFace s N θ j) := by
  let v := s.scheduled d.fit d.small hj.le
  have ht := Real.log_le_log (d.fit.pos hj.le) (d.fit.site_le h (Nat.le_succ j) hj)
  have hl := d.level_open hj.le
  have he := (d.nearFace_range h hj le_rfl hl v.arc ht hA).2
  have hh := (d.scheduled_radius h hj.le).2.1
  have hr := (Real.le_sqrt (d.fit.pos hj.le).le (s.grid.pos _).le).mp hh
  have hg : 1+q.setup.g ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  rw [pow_succ' A (4*(pdepth θ 32+2)+5),mul_assoc]
  exact hr.trans (((s.grid.step _ hl).2.trans
    (mul_le_mul_of_nonneg_right hg (s.grid.pos _).le)).trans
      (mul_le_mul_of_nonneg_left he s.pos.le))

theorem relay_outage (q : Plan β) (B θ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {N M C : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      Regime C N θ → ∀ {j : ℕ}, j < Tangent.Radii.count N A θ →
      d.room.self_of_nhds.Activation (level s N θ j)
        (Real.exp (-A/50)) →
      ∀ x, 2*(Seed.product P : Measure (ℕ→Ω)).real
        (d.room.self_of_nhds.safe (level s N θ j) \ d.relayCalm j x) ≤ Real.exp (-A/80) := by
  let o := 4*(pdepth θ 32+2)+5+1
  filter_upwards [Room.rare_window q (o+1) (show (0:ℝ) < 1/50 by norm_num),
    eventually_ge_atTop (Room.startFactor B)] with A hr ha P W φ m N M C s w d h j hj he x
  have hτ : d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-(1/50)*A)) := by
    intro l hl i
    rw [show -((1:ℝ)/50)*A = -A/50 by ring]
    exact he l hl i
  obtain ⟨E,_,hp,hq⟩ := d.relay_rare hj.le x hτ (Real.exp_pos _).le o (d.relay_rare_scale h hj ha)
  have hs : d.room.self_of_nhds.safe (level s N θ j) \ d.relayCalm j x ⊆ E := by
    intro z hz
    by_contra hn
    exact hz.2 ⟨hz.1,hq z hn⟩
  have hl := (Nat.cast_le.mpr (d.level_open hj.le).le).trans s.grid.count
  exact (mul_le_mul_of_nonneg_left ((measureReal_mono hs).trans hp) zero_le_two).trans
    ((hr hl).trans (Real.exp_le_exp.mpr (by linarith only [s.pos])))

theorem relay_curtail {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ν ρ : Measure Z} [IsFiniteMeasure ρ]
    {f : Z → E} {L : ℝ} (h : Capped ρ 256 f L)
    (hle : ν ≤ ρ) (hs : ν.real Set.univ ≤ Real.exp (-A/80)) :
    Capped ν 128 f (L*Real.exp (-(A/(80*256)))) := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le ρ hle
  have ht := (h.mono_measure hle).short Set.univ (K:=A/(80*256))
    (by rw [show -256*(A/(80*256)) = -A/80 by ring];exact hs)
  rwa [Measure.restrict_univ] at ht

end Board
end Gauge
end Critical.Shield.Method.Vary
