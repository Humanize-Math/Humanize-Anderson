import Critical.AnnulusFreeRepresentative
import Critical.AnnulusFreeMotionShift
import Critical.AnnulusFreeMaterialCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateLpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularCycleRateLpSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateLpBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


private theorem sections_lp {E Z T : Type} [NormedAddCommGroup E]
    [MeasurableSpace Z] [MeasurableSpace T] {μ : Measure Z} {ν : Measure T}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : Z × T → E}
    (hm : StronglyMeasurable F) (hf : MemLp F 128 (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun z => F (z,t)) 128 μ := by
  filter_upwards [(hf.integrable_norm_rpow (by norm_num) (by norm_num)).prod_left_ae]
    with t ht
  have ha : AEStronglyMeasurable (fun z => F (z,t)) μ :=
    (hm.comp_measurable (measurable_id.prodMk (measurable_const (a:=t)))).aestronglyMeasurable
  exact (integrable_norm_rpow_iff (p:=128) ha (by norm_num) (by norm_num)).mp ht

private theorem sections_transfer {E Z T : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace Z] [MeasurableSpace T] {μ : Measure Z} {ν : Measure T}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : Z × T → E} {G : T × Z → E}
    (hm : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (h : ∀ᵐ z ∂μ, ∀ᵐ t ∂ν, F (z,t) = G (t,z)) :
    ∀ᵐ t ∂ν, ∀ᵐ z ∂μ, F (z,t) = G (t,z) := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have hh : StronglyMeasurable (fun q : Z × T => G (q.2,q.1)) :=
    hg.comp_measurable (measurable_snd.prodMk measurable_fst)
  exact (Measure.ae_ae_comm (p:=fun z t => F (z,t) = G (t,z))
    (measurableSet_eq_fun hm.measurable hh.measurable)).mp h

theorem step_measured (hj : j < endIndex) (X : TangentV) (t : UnitTorus) :
    StronglyMeasurable (fun z => d.stepDirection hj X z t) :=
  ((d.twist_meas hj X).comp_measurable
    (measurable_const (a:=t) |>.prodMk measurable_id)).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

theorem step_moment (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      MemLp (fun z => d.stepDirection hj X z t) 128 (ν₀) := by
  let V := d.motion (k:=j+1) hj X
  let T (p) (q : (ℕ → Ω) × UnitTorus) := V.perturb.term q.2 p q.1
  let F (q : (ℕ → Ω) × UnitTorus) : D₀ := ∑ p ∈ d.batch (k:=j+1) hj j, T p q
  have hm : StronglyMeasurable F :=
    Finset.stronglyMeasurable_sum _ fun p _ =>
      measured_term W V.measures ((d.pairs (k:=j+1) hj).stencil (endLevel)) p
  have hL : MemLp F 128 ((ν₀).prod volume) := by
    refine memLp_finset_sum (f:=T) (d.batch (k:=j+1) hj j) (fun p hp => ?_)
    simpa only [Nat.cast_ofNat] using d.term_moment (k:=j+1) hj X (Finset.mem_filter.mp hp).1 128
  have he : ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ᵐ z ∂ν₀, F (z,t) = d.twist hj X z t := by
    have hs : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
        F (z,t) = d.twist hj X z t := by
      unfold F T V twist
      exact d.slice_formula hj X
    exact sections_transfer (E:=D₀) (μ:=ν₀) (ν:=volume) (F:=F)
      (G:=fun q : UnitTorus × (ℕ → Ω) => d.twist hj X q.2 q.1)
      hm (d.twist_meas hj X) hs
  filter_upwards [he,sections_lp hm hL] with t ht hi
  exact (hi.ae_eq ht).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

theorem readRoot_mem (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) :
    MemLp (d.readRoot hj.le X) 128 (d.pointLaw (j+1)) := by
  letI : IsFiniteMeasure (d.pointLaw j) := by unfold pointLaw; infer_instance
  have hi : MemLp (d.rowRoot hj.le X) 128 (d.pointLaw j) :=
    (d.current_mem hj.le hj.le X).sub (memLp_const _)
  exact (hi.mono_measure (Measure.restrict_mono
    (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl)).ae_eq
      (d.readRoot_eq hj hr X).symm

theorem step_regular (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      StronglyMeasurable (fun z => d.rowTest hj.le z (d.stepDirection hj X z t)) ∧
      MemLp (fun z => d.rowTest hj.le z (d.stepDirection hj X z t)) 128 (ν₀) := by
  obtain ⟨hm,_,L,hL⟩ := d.rowTest_regular hj.le
  filter_upwards [d.step_moment hj X] with t ht
  have hh : StronglyMeasurable (fun z => d.rowTest hj.le z (d.stepDirection hj X z t)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (hm.prodMk (d.step_measured hj X t))
  exact ⟨hh,ht.of_le_mul (c:=L) hh.aestronglyMeasurable (.of_forall fun z =>
    (d.rowTest hj.le z).le_of_opNorm_le (hL z) _)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
