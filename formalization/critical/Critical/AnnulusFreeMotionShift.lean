import Critical.AnnulusFreeSpinMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleTwistFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleTwistSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleTwistBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem fields_meas {α Z E : Type} [MeasurableSpace α] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n l : ℕ} [NeZero n]
    (hm : 4*l ≤ n) (d₀ : ℝ)
    (Y V : α → FreeSum.Cell n → Z → ℝ)
    (h : α → FreeSum.Cell n → E) (P : α → FreeSum.Cell n → Z → E)
    (hY : ∀ i, Measurable (fun q : α × Z => Y q.1 i q.2))
    (hV : ∀ i, Measurable (fun q : α × Z => V q.1 i q.2))
    (hh : ∀ i, StronglyMeasurable (fun q : α × Z => h q.1 i))
    (hP : ∀ i, StronglyMeasurable (fun q : α × Z => P q.1 i q.2)) :
    StronglyMeasurable (fun q : α × Z => whirl hm (Y q.1) (V q.1) (h q.1) (P q.1) d₀ q.2) := by
  unfold whirl
  apply StronglyMeasurable.const_smul
  refine Finset.stronglyMeasurable_sum _ fun i _ => ?_
  refine Finset.stronglyMeasurable_sum _ fun k _ => ?_
  apply StronglyMeasurable.const_smul
  exact ((hV k).stronglyMeasurable.smul (hP i)).sub ((hY i).stronglyMeasurable.smul (hh k))

theorem twist_meas (hj : j < endIndex) (X : TangentV) :
    StronglyMeasurable (fun z : UnitTorus × (ℕ → Ω) => d.twist hj X z.2 z.1) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := (d.motion (k:=j+1) hj X).measures.realize W S
  letI := d.slice_pos hj
  exact fields_meas (d.slice_order hj) (d.rowDen hj) (d.rowValue hj X) (d.rowNoise hj)
    (d.rowBasis hj) (d.rowGradient hj X)
    (fun i => Y.tested (d.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (d.rowTag hj i)))
    (fun i => (S.measured (d.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (d.rowTag hj i))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem move_integrals {X E : Type} [MeasurableSpace X] {μ : Measure (X × X)}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    (x : UnitTorus) (J : E ≃ₗᵢ[ℝ] E)
    (T : X → UnitTorus → E) (h : StronglyMeasurable (fun z : UnitTorus × X => T z.2 z.1))
    (ht : ∀ t, ∀ᵐ z ∂μ, J (T z.1 t) = T z.2 (t+x)) :
    ∀ᵐ z ∂μ, J (∫ t, T z.1 t) = ∫ t, T z.2 t := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have ha : Measurable (fun a : UnitTorus × (X × X) => J (T a.2.1 a.1)) :=
    J.continuous.measurable.comp
      (h.measurable.comp (measurable_fst.prodMk measurable_snd.fst))
  have hb : Measurable (fun a : UnitTorus × (X × X) => T a.2.2 (a.1+x)) :=
    h.measurable.comp
      ((measurable_fst.add_const x).prodMk measurable_snd.snd)
  have he : ∀ᵐ z ∂μ, ∀ᵐ t ∂(volume : Measure UnitTorus), J (T z.1 t) = T z.2 (t+x) :=
    (Measure.ae_ae_comm (p:=fun t (z : X × X) => J (T z.1 t) = T z.2 (t+x))
      (measurableSet_eq_fun ha hb)).mp (.of_forall fun t => ht t)
  filter_upwards [he] with z hz
  calc
    _ = ∫ t, J (T z.1 t) := (J.toLinearIsometry.integral_comp_comm _).symm
    _ = ∫ t, T z.2 (t+x) := integral_congr_ae hz
    _ = _ := integral_add_right_eq_self (T z.2) x

theorem shift_average (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.ShiftClosed π) {hj : j < endIndex} (h : d.Travels π hj.le X) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (∫ t, d.twist hj X z.1 t) =
       ∫ t, d.twist hj X z.2 t := by
  letI : IsProbabilityMeasure π.law := π.probability
  exact move_integrals x (shiftBundle (endLevel+1) x)
    (d.twist hj X) (d.twist_meas hj X) (h.shift_twist (hj:=hj) hm hc hs)

theorem travels (hm : MovingProbes m) (hc : (h₀).FrozenMatch) (hs : d.ShiftClosed π)
    (hj : j ≤ endIndex) (X : TangentV) : d.Travels π hj X := by
  induction j with
  | zero =>
    have hn (z : ℕ → Ω) : (d.motion (Nat.zero_le (endIndex)) X).perturb.average volume z = 0 := by
      unfold Tangent.Motion.average
      simp only [d.motion_first X,integral_zero]
    exact .of_forall fun z => by rw [hn,hn,map_zero]
  | succ j ih =>
    have hp := ih (Nat.le_of_succ_le hj)
    have hw := d.whirl_average hj X
    filter_upwards [hp,d.shift_average π hm hc hs (hj:=hj) hp,
      π.left.quasiMeasurePreserving.ae hw,π.right.quasiMeasurePreserving.ae hw] with z hz ht h₁ h₂
    rw [← h₁,← h₂,map_sub,hz] at ht
    exact sub_left_inj.mp ht

end Board
end Gauge
end Critical.Shield.Method.Vary
