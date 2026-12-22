import PaperAlignment.ShapeMovedCenter
import PaperAlignment.ShapeJumpRetained
import Critical.AnnulusFreeClippedCube

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedCostOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
structure Payment : Prop where
  retained : board.ShapeRetention
  first : kineticCost (stage) ≤ Real.exp ((historyExponent m+11)*A)
  report : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A

theorem payment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1}
      {N θ M : ℝ} {w : Input} (d : Board (F.pinned r) w N θ M), A/2 ≤ -w.1 →
      d.room.self_of_nhds.data.g ≤ 1 → Payment d := by
  filter_upwards [shapeRetention W φ ψ m B hM, shape_account W φ ψ m B]
    with A ha hb F r N θ M w d hl ht
  have hh := ha d hl ht
  have hk := bill_price (s:=F.pinned r) (hb r (F.pinned r))
    (by linarith only [historyExponent_nonneg m] : 10 ≤ historyExponent m + 10)
  rw [show historyExponent m + 10 + 1 = historyExponent m + 11 by ring] at hk
  exact ⟨hh,(le_add_of_nonneg_right (Real.exp_pos _).le).trans hk,hh.report⟩

def fullRead (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) : ℝ :=
  centeredMeasurement board hj X t i z - board.cellProbe hj t i (centeringShift board hj X)

theorem fullRead_good (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {z : ℕ → Ω} (hz : z ∈ board.good) :
    fullRead board hj X t i z = reading board hj X (tile t i) z := by
  rw [fullRead,←centered_on_good board hj X t i z hz,sub_sub_cancel]

theorem fullRead_bound (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) {c : ℝ} (hh : Full board X 256 H c)
    (hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H) :
    Bound ν₀ 256 (fullRead board hj X t i)
      (9*(Shot.readingCost (ℓ₀)*(4/β^2))*(Real.exp (c*A)*H)) := by
  let Y := Real.exp (c*A)*H
  let a := board.site hj.le
  let D := 4/β^2 / a.S
  let p := (stage).scheduled board.fit board.small hj.le
  let Z := fun z => physicalMap p (stageRoom) (rₓ) z X
  let F := current board hj.le hj.le X
  let G := (stageRoom).safe (level (stage) N τ j)
  have hy : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hw := hh.2.1 _ p.bound
  have hF : Capped ν₀ 256 F (D*(3*Y)) :=
    (current_256 board hj.le hj.le X hw (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine ((forward_256 board hj.le X hw).mono (mul_le_mul_of_nonneg_left ?_ hd)).major ?_
    · change _ + Y ≤ _
      unfold Y at hy ⊢
      linarith only [hy,hz]
    refine .of_forall fun z => ?_
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz' : z ∈ Gᶜ
    · rw [Set.indicator_of_mem hz']
    rw [Set.indicator_of_not_mem hz',norm_zero]
    exact norm_nonneg _
  have hX := ((hF.center (by decide)).sub hZ (by decide))
  have hr := Shot.readingCost_pos (ℓ₀)
  have hu := under ((board.radius_upper hj.le).trans (by linarith only [(stage).pos]))
  have hme : AEStronglyMeasurable (fullRead board hj X t i) (ν₀) :=
    (row_direction_zero board hj.le X hb (board.cellProbe hj t i)).1.1.sub aestronglyMeasurable_const
  refine ((hX.weighted (mul_nonneg hr ha.le) ?_).bound hme).mono ?_
  · refine .of_forall fun z => ?_
    have he : rowDirection board hj.le X z - centeringShift board hj X =
        (F z - ∫ b, F b ∂ν₀) - Gᶜ.indicator Z z := by
      let U := rowArm a z (-fedValue board hj.le X (level (stage) N τ j) z)
      have hf : F z = Z z + U := current_resolved board hj.le X z
      rw [hf]
      change (G.indicator Z z - seedEntry board hj.le X + U) -
        ((∫ b, F b ∂ν₀) - seedEntry board hj.le X) = _
      by_cases hg : z ∈ G
      · rw [Set.indicator_of_mem hg,Set.indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hg)]
        abel
      rw [Set.indicator_of_not_mem hg,Set.indicator_of_mem (show z ∈ Gᶜ from hg)]
      abel
    rw [fullRead,centeredMeasurement,←map_sub,he]
    exact Shot.cube_cost p (stageRoom) hu (board.fit.pos hj.le) (ℓ₀) _ _
  have he : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
  refine le_of_eq (Eq.trans ?_ (show 9*(Shot.readingCost (ℓ₀)*(a.S*D))*Y = _ from by
    rw [he]))
  ring

theorem fullRead_price (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (fullRead board hj X t i) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-1/6:ℝ)*H := by
  have hp := (stage).pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost (stage) ≤ Real.exp ((historyExponent m + 11)*A) :=
    hm.first
  have hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,fullRead_bound board hj t i hb hh hz,tail_integral_exponent hn board.fit.low
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,board.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

theorem live_uncut (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hm : Payment board) (hs : board.SafeCost)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hh : 0 ≤ H) :
    Bound (board.pointLaw j) 128 (fullRead board hj X t i)
      (2*cellPrice N M*((d₀).rows.D j X + Sensor.reserve N H/2)) := by
  let c := historyExponent m+52
  let Y := Real.exp (c*A)*H
  let a := board.site hj.le
  let D := 4/β^2 / a.S
  let p := (stage).scheduled board.fit board.small hj.le
  have hp := (stage).pos
  have hc : kineticCost (stage) ≤ Real.exp ((historyExponent m + 11)*A) :=
    hm.first
  have hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Y := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    unfold Y c
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hh
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hF : Capped ν₀ 256 (current board hj.le hj.le X) (D*(3*Y)) :=
    (current_256 board hj.le hj.le X (hhi.2.1 _ p.bound) (hhi.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; linarith only [hz]) hd)
  obtain ⟨U,hU,hU'⟩ := hF
  have hx₀ := board.shapeCube hj.le X (D:=D*(3*Y)) ⟨U,hU.limit (by decide : 128 ≤ 256),hU'⟩ (tile t i)
  have heq : feedback board hj X (tile t i) = -(reading board hj X (tile t i)) :=
    funext (opposite_read board hj X t i)
  have hx := hx₀
  change Bound (board.pointLaw j) 128 (feedback board hj X (tile t i)) _ at hx
  rw [heq] at hx
  have he : board.penalty j * (3*Y) ≤ Sensor.reserve N H := by
    refine le_trans ?_ (live_reserve_tail hn board.fit.low hh)
    have h₁ : 3 ≤ Real.exp A := by linarith only [board.fit.low,hn,Real.add_one_le_exp A]
    have h₂ : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le hh
    refine (mul_le_mul (board.penalty_bound _ hm.report (hs _ hj.le))
      (mul_le_mul_of_nonneg_right h₁ h₂) (by positivity) (Real.exp_pos _).le).trans_eq ?_
    unfold Y c
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  have he' : Real.sqrt ((ν₀).real ((stageRoom).safe (level (stage) N τ j))ᶜ) *
      (Reading.report_bound.choose * a.S * (D*(3*Y))) ≤ Sensor.reserve N H := by
    refine le_trans (le_of_eq ?_) he
    have hD : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
    unfold penalty
    rw [← hD]
    ring
  have hx' : Bound (board.pointLaw j) 128 (reading board hj X (tile t i))
      (2*cellPrice N M*((d₀).rows.D j X + Sensor.reserve N H/2)) := by
    have hx' : Bound (board.pointLaw j) 128 (reading board hj X (tile t i)) _ :=
      ⟨hx.pos,by simpa using hx.measured.neg,by simpa using hx.upper⟩
    refine hx'.mono ?_
    change cellPrice N M * _ ≤ _
    rw [show 2*cellPrice N M*((d₀).rows.D j X + Sensor.reserve N H/2) =
      cellPrice N M * (2*(d₀).rows.D j X + Sensor.reserve N H) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he') (by unfold cellPrice; positivity)
  have had : reading board hj X (tile t i) =ᵐ[board.pointLaw j] fullRead board hj X t i := by
    filter_upwards [ae_restrict_mem ((stageRoom).safe_meas p.bound)] with z hz'
    change board.cellProbe hj t i (current board hj.le hj.le X z - ∫ b, current board hj.le hj.le X b ∂ν₀) =
      board.cellProbe hj t i (rowDirection board hj.le X z) -
        board.cellProbe hj t i (centeringShift board hj X)
    rw [row_direction_at board hj.le X z hz',centeringShift,map_sub,map_sub,map_sub]
    abel
  exact ⟨hx'.pos,hx'.measured.congr had,(eLpNorm_congr_ae had).symm.le.trans hx'.upper⟩


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end