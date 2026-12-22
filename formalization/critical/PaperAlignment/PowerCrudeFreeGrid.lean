import PaperAlignment.PowerCrudeFreePhysical
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared
import Critical.MeterDomain
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open private room_nhds from Critical.MeterDomain

theorem free_board_room (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hJ : 0 < J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State},
      Trajectory.Body.Safe β J A x → ∀ᶠ u in 𝓝 (-A,x,0), s.Room u := by
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [Gauge.clock_bound W φ q m,he.eventually (gt_mem_nhds
    (show 0 < β/256 from div_pos q.beta (by norm_num))),
    eventually_gt_atTop (1:ℝ),eventually_gt_atTop (64*J)] with A hc hk hA hJ'
  intro s x hx
  refine room_nhds s ?_ ?_ ?_ ?_ (hx.small.trans_lt hk)
  · simpa only [neg_neg] using hA
  · simpa only [neg_neg] using (Nat.lt_floor_add_one A).le
  · simpa only [neg_neg] using s.strength_open hx (hc s hx)
  · simpa only [neg_neg] using mass_open hJ hJ' s.pos hx

/-- The good event can be fixed at the last mesh level. The mesh itself
is constructed at every sufficiently large scale from the physical bounds. -/
theorem free_board_exists (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hβ : β ≤ 1/100000000) (hJ : 0 < J) (hθ : 0 < θ) (ht : θ ≤ 1/5000) (hM : 0 < M) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {x : State},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      ∃ d : Board s (-A,x,0) N θ M, d.good =
        d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) := by
  obtain ⟨U,hu⟩ := eventually_atTop.1 (free_board_room W φ m B hJ)
  filter_upwards [eventually_ge_atTop U,Tangent.Radii.fits hθ (ht.trans (by norm_num)),
    Tangent.Radii.prepared hθ hM,Tangent.Radii.regime (le_refl (0:ℝ)) hθ ht]
    with N hn hf hp hr
  intro A s x ha ha' hx
  have hw := hu A (hn.trans ha) (s:=s) hx
  have hf' := hf ha ha'
  let d := Board.create hf' hβ hw (fun {_} hk => hp hf' hk)
    (show MeasurableSet (Set.univ : Set (ℕ → Ω)) from MeasurableSet.univ)
  refine ⟨d,?_⟩
  exact (create_good_of_monotone hf' hβ hw (fun {_} hk => hp hf' hk) MeasurableSet.univ
    (fun i hi => d.level_le le_rfl hi hr)).trans (Set.inter_univ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
