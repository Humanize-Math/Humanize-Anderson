import PaperAlignment.ShapeMovedCost
import PaperAlignment.ShapeMovedShift
import Critical.AnnulusFreeClippedPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedClipOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedClipSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedClipBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric

theorem trim_opposite (A t : ℝ) : -Shot.trim A (-t) = Shot.trim A t := by
  have h := Real.exp_pos (10*A)
  simp only [Shot.trim, max_def, min_def]
  split_ifs <;> linarith

def SavedPair (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (r : ℝ) : Prop :=
  let Z := (stageRoom).safe (level (stage) N τ j)
  Capped ((Twin.law (ν₀) (board.localRead_le hj t i)).restrict (Z ×ˢ Z)) 128
    (fun p => board.cellProbe hj t i (current board hj.le hj.le X p.1 -
      current board hj.le hj.le X p.2)) r


open scoped ProbabilityTheory

def clip_test (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ N⁻¹ ∧
    ∀ z ∈ board.good, Real.exp (10*A)*Shot.factor A (rₓ) w.2.1.2.1 X <
      |reading board hj X (tile t i) z| → z ∈ U

def uncutRead (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :=
  (ν₀)[centeredMeasurement board hj X t i | board.localRead hj t i]

theorem clipped_price (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) (hm : Payment board) (hs : board.SafeCost)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N τ M)
    (ht : τ ≤ 1/100000000) (hlarge : 4096 ≤ FreeSum.allowance N τ)
    (hp : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : SavedPair board hj X t i (N^(-1/7:ℝ)*H))
    (hv : clip_test board hj X t i) :
    let r := N^(-1/7:ℝ)*H
    let R := (d₀).rows.D j X + Sensor.reserve N H/2
    let G := uncutRead board hj X t i
    Bound ν₀ 128 G (FreeSum.allowance N τ*R/8) ∧
      Bound ν₀ 128 (fun z => centeredMeasurement board hj X t i z - G z) (3*r) ∧
      Bound ν₀ 2 (fun z => G z - (-normalization A (rₓ) w.2.1.2.1 X) * Move.rowValue board hj X t i z)
        ((N^τ)⁻¹*R) := by
  intro r R G
  let c := (Shot.factor A (rₓ) w.2.1.2.1 X)
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := fullRead board hj X t i
  let b := motionRows board X (j+1) j
  let L := b.read (tile t i)
  let F := -L
  have hF : Measurable F :=
    (b.measured.comp (measurable_const.prodMk measurable_id)).neg
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have h₀' := clipped_room hq hlarge ht ((d₀).nonnegative X j hj.le).1 hh'
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=FreeSum.allowance N τ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨D,hY,hD⟩ := fullRead_price board hj t i hb hm hh hf hn hsmall
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-1/6:ℝ) ≤ -1/7)) hh')
  have hX := live_uncut board hj t i hm hs hh hf hn hh'
  let S := (stageRoom).safe (level (stage) N τ j)
  have hS : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hS' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hp
  have hi := row_direction_zero board hj.le X hb (board.cellProbe hj t i)
  have h₁ : Bound ν₀ 128 G (2*(2*cellPrice N M*R+r)) ∧
      Bound ν₀ 128 (fun z => centeredMeasurement board hj X t i z - G z) (3*r) := by
    refine Twin.conditional_row (a:=-board.cellProbe hj t i (centeringShift board hj X))
      (board.localRead_le hj t i) hi.1 hi.2 ?_ hS hS' hD' ?_ ?_
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hY
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hX.capped
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold centeredMeasurement
    rw [row_direction_at board hj.le X z.1 hz.1,
      row_direction_at board hj.le X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
  refine ⟨h₁.1.mono h₀'.1,h₁.2,?_⟩
  have hF' : F =ᵐ[ν₀] board.good.indicator (fun z => Shot.trim A (Y z/c)) := by
    filter_upwards [motionRows_eq board (k:=j+1) hj X (Nat.lt_succ_self j)] with z hz
    change -(b.read _ z) = _
    rw [show b.read (tile t i) z = _ from hz (tile t i)]
    by_cases hz' : z ∈ board.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y,c,fullRead_good board hj X t i hz',opposite_read board hj X t i z,
        board.shapeFactor_eq X,neg_div]
      exact trim_opposite _ _
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz',neg_zero]
  obtain ⟨U,hU,hτ,hu⟩ := hv
  have hclip := Shot.clipped_second hY board.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD') hF hF' hc
      (hX.mono_measure (Measure.restrict_mono (board.safe j hj) le_rfl)) hU hτ
      (fun z hz => by rw [fullRead_good board hj X t i hz]; exact hu z hz)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [F,L,b,Pi.neg_apply,norm_neg,Real.norm_eq_abs] using
        (motionRows board X (j+1) j).bound (tile t i) z)
  have hwF : -Move.rowValue board hj X t i =ᵐ[ν₀] fun z => ((ν₀)[F|board.localRead hj t i]) z - ∫ b, F b ∂ν₀ := by
    filter_upwards [row_conditional board hj X t i, condExp_neg (μ:=ν₀) L (board.localRead hj t i)] with z hz hz'
    change -(Move.rowValue board hj X t i z) = _
    rw [hz]
    change -(_-_) = ((ν₀)[-L|board.localRead hj t i]) z - ∫ b, -(L b) ∂ν₀
    rw [hz',Pi.neg_apply,integral_neg]
    abel
  have hq' := (Twin.projected_clipping (board.localRead_le hj t i)
    (by decide : (2:ℕ) ≠ 0) hwF hi.1 hi.2 hfi
    (d:=board.cellProbe hj t i (centeringShift board hj X)) hclip).mono h₀'.2
  simpa only [board.shapeFactor_eq X,Pi.neg_apply,mul_neg,neg_mul,c] using hq'


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end