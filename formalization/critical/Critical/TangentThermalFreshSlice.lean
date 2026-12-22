import Critical.TangentThermalFreshLine
import Critical.AnnulusFrozenMiss
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFreshSliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {D : ℕ}

def heatSlice (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₀ :=
  ∫ t, ∑ e ∈ d.batch hk i,
    hits D x t e • ((d.motion hk X).perturb.term t e z)

theorem slice_bound (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ‖d.heatSlice hk X i D x z‖ ≤ d.hitSum hk X i D x z := by
  filter_upwards [d.hits_integrable hk X D x] with z hz
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hz i) (.of_forall fun t => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ hits D x t e by unfold hits;split <;> norm_num)]

theorem slice_integrable (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, Integrable (fun t => ∑ e ∈ d.batch hk i,
      hits D x t e • ((d.motion hk X).perturb.term t e z)) volume := by
  filter_upwards [d.term_integrable hk X] with z hz
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  refine hu.norm.mono' ((hits_meas D x p).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hits_size _ _ _ _)

def heatRemainder (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₀ :=
  (d.motion hk X).perturb.average volume z -
    (d.motion (hi.trans hk) X).perturb.average volume z - d.heatSlice hk X i D x z

theorem heat_remainder (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (T : D₀ →L[ℝ] V),
      (∀ e ∈ d.batch hk i, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t e = 0 →
        T ((d.motion hk X).perturb.term t e z) = 0) →
      T (d.heatRemainder hk hi X D x z) = 0 := by
  classical
  filter_upwards [d.prefix_average hi hk X,d.term_integrable hk X,d.slice_integrable hk X i D x]
    with z he hf hg
  intro V _ _ _ T hT
  let F := (d.motion hk X).perturb
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => hf e (Finset.mem_filter.mp h).1)
  have he' : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ e ∈ d.batch hk i,
      hits D x t e = 0 → T (F.term t e z) = 0 :=
    (ae_ball_iff (d.batch hk i).countable_toSet).mpr hT
  rw [heatRemainder,he,heatSlice,map_sub,←T.integral_comp_comm hu,←T.integral_comp_comm hg,sub_eq_zero]
  refine integral_congr_ae (he'.mono fun t ht => ?_)
  dsimp only
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun e hv => ?_
  by_cases h : hits D x t e = 0
  · rw [h,zero_smul,map_zero]
    exact ht e hv h
  have h₁ : hits D x t e = 1 := by
    unfold hits at h ⊢
    split
    · rfl
    · rename_i hn
      exact False.elim (h (if_neg hn))
  rw [h₁,one_smul]

end Board
end Gauge
end Critical.Shield.Method.Vary
