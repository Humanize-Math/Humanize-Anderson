import PaperAlignment.ShapeMovedMaterial
import Critical.AnnulusFreePointRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedRegularOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedRegularSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedRegularBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedRegularVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "u₀" => Real.exp (-((historyExponent m+62)*A))
local notation "Q₀" => FreeSum.allowance N τ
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

theorem step_measured (hj : j < endIndex) (X : Bloc) (t : UnitTorus) :
    StronglyMeasurable (fun z => stepDirection board hj X z t) :=
  ((twist_meas board hj X).comp_measurable
    (measurable_const (a:=t) |>.prodMk measurable_id)).const_smul ((-normalization A (rₓ) w.2.1.2.1 X))

theorem step_moment (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      MemLp (fun z => stepDirection board hj X z t) 128 (ν₀) := by
  let V := shapeMotion board (k:=j+1) hj X
  let T (p) (q : (ℕ → Ω) × UnitTorus) := V.perturb.term q.2 p q.1
  let F (q : (ℕ → Ω) × UnitTorus) : D₀ := ∑ p ∈ board.batch (k:=j+1) hj j, T p q
  have hm : StronglyMeasurable F :=
    Finset.stronglyMeasurable_sum _ fun p _ =>
      measured_term W V.measures ((board.pairs (k:=j+1) hj).stencil (endLevel)) p
  have hL : MemLp F 128 ((ν₀).prod volume) := by
    refine memLp_finset_sum (f:=T) (board.batch (k:=j+1) hj j) (fun p hp => ?_)
    simpa only [Nat.cast_ofNat] using term_moment board (k:=j+1) hj X (Finset.mem_filter.mp hp).1 128
  have he : ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ᵐ z ∂ν₀, F (z,t) = twist board hj X z t := by
    have hs : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
        F (z,t) = twist board hj X z t := by
      unfold F T V twist
      exact slice_formula board hj X
    exact sections_transfer (E:=D₀) (μ:=ν₀) (ν:=volume) (F:=F)
      (G:=fun q : UnitTorus × (ℕ → Ω) => twist board hj X q.2 q.1)
      hm (twist_meas board hj X) hs
  filter_upwards [he,sections_lp hm hL] with t ht hi
  exact (hi.ae_eq ht).const_smul ((-normalization A (rₓ) w.2.1.2.1 X))

theorem readRoot_mem (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    MemLp (readRoot board hj.le X) 128 (board.pointLaw (j+1)) := by
  rw [← law_next board hj]
  letI : IsFiniteMeasure ((d₀).law j) := isFiniteMeasure_of_le _ ((d₀).le j)
  have hi : MemLp (rowRoot board j X) 128 ((d₀).law j) :=
    (physicalRow_mem board hj.le hj.le X (upperValue_eq board hj.le X)).sub
        (memLp_const (Reading.projected ((d₀).expected j X)))
  exact (hi.mono_measure (physical_law_le board hj hr)).ae_eq
      (readRoot_eq board hj hr X).symm

theorem step_regular (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      StronglyMeasurable (fun z => board.rowTest hj.le z (stepDirection board hj X z t)) ∧
      MemLp (fun z => board.rowTest hj.le z (stepDirection board hj X z t)) 128 (ν₀) := by
  obtain ⟨hm,_,L,hL⟩ := board.rowTest_regular hj.le
  filter_upwards [step_moment board hj X] with t ht
  have hh : StronglyMeasurable (fun z => board.rowTest hj.le z (stepDirection board hj X z t)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (hm.prodMk (step_measured board hj X t))
  exact ⟨hh,ht.of_le_mul (c:=L) hh.aestronglyMeasurable (.of_forall fun z =>
    (board.rowTest hj.le z).le_of_opNorm_le (hL z) _)⟩

def MeasuredRows (X : Bloc) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      CheckReadings (OffBall.regions W) H₁ t (M*Real.log N) (c₁)
        ((d₀).rows.D j X + Sensor.reserve N H/2) g
        ((Sensor.reserve N H/2)/(2+4*v.envelope)) (localCap N τ) H v
        (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z)
        (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z)
        (board.rowBasis hj t) (board.cellRate hj t) (readRoot board hj.le X) (board.rowTest hj.le)
        ((stageRoom).safe (level (stage) N τ (j+1))) (board.rowBackground hj.le)
        (rowDirection board hj.le X) (fun z => stepDirection board hj X z t)

def PointRows (X : Bloc) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      PointReadings (OffBall.regions W) H₁ t (M*Real.log N) (c₁)
        ((d₀).rows.D j X + Sensor.reserve N H/2) g
        ((Sensor.reserve N H/2)/(2+4*v.envelope)) (localCap N τ) H v
        (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z)
        (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z)
        (board.rowBasis hj t) (board.cellRate hj t) (readRoot board hj.le X) (board.rowTest hj.le)
        ((stageRoom).safe (level (stage) N τ (j+1))) (board.rowBackground hj.le)
        (rowDirection board hj.le X) (fun z => stepDirection board hj X z t)


theorem point_to_measured (hr : Regime C N τ) (hm : 0 < M) (hq : Shortage N τ M)
    (p : PointRows board X j g H) : MeasuredRows board X j g H := by
  intro hp hj
  letI := board.slice_pos hj
  filter_upwards [p hp hj,step_regular board hj X] with t ht hu
  intro H₁ h₁ hh
  exact (ht H₁ h₁ hh).checked (mul_pos hm (zero_lt_one.trans_le hq.scale))
    (readRoot_strong board hj.le X) hu.1 (readRoot_mem board hj hr X) hu.2


variable {board}
theorem MeasuredRows.material (h : MeasuredRows board X j g H)
    (hM : 0 < M) (hq : Shortage N τ M) : MaterialRows board X j g H := by
  intro hp hj
  letI := board.slice_pos hj
  filter_upwards [h hp hj] with t ht
  intro H₁ h₁ hh
  dsimp only
  intro b hY hP hb hD
  have hc := ht H₁ h₁ hh
  rw [← hY,← hP,← hb] at hc
  refine hc.fitted hD ?_ h₁ hh (fun R => (OffBall.rawInfo W R).le) ?_ ?_ ?_
  · rw [hY,hP,hb]
    exact funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  · exact mul_pos hM (zero_lt_one.trans_le hq.scale)
  · rw [abs_of_pos hM]
    nlinarith only [hq.scale,mul_nonneg hM.le (zero_le_one.trans hq.scale)]
  · exact ((twist_meas board hj X).comp_measurable
      (measurable_const (a:=t) |>.prodMk measurable_id)).const_smul ((-normalization A (rₓ) w.2.1.2.1 X))


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
