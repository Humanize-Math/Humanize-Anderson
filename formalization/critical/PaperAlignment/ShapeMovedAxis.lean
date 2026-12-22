import PaperAlignment.ShapeMovedBelt
import PaperAlignment.ShapeMovedAcross
import Critical.AnnulusFreeRareFresh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedAxisOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedAxisSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedAxisBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local instance movedAxisVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

def RemoteRoot (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)),
    let v := board.exactView hj hp
    ∀ p : PT, (ℓ₀)*rad j < dist p.1 p.2 →
      Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1)))) 128
        (fun z => (v.kernel (Move.readRoot board hj.le X z) p).re)
        ((if dist p.1 p.2 ≤ A^2*rad j then N^(-14:ℝ)*H else Real.exp (-17*A)*H)/(rad j)^6)

private theorem axis_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℝ} {a D T u b : ℝ}
    (hi : Integrable Y μ) (hc : (∫ z, Y z ∂μ) = 0)
    (hy : Bound μ 256 (fun z => Y z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-127*T) ≤ u)
    (h : Capped (μ.restrict S) 128 (fun z => Y z + a) b) :
    Capped (μ.restrict S) 128 Y (b+(b+u)) := by
  let Z := fun z => Y z + a
  have hn : Bound μ 2 (Sᶜ.indicator Z) (D * Real.exp (-127*T)) := by
    refine ((hy.shorten (by decide : 2 ≤ 256) (by decide) _).indicator hs.compl).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(256:ℕ))).trans_eq ?_) hy.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hl := (h.bound (hy.measured.mono_measure Measure.restrict_le_self)).indicator hs
  have hu : Bound μ 2 Z (b+u) := by
    have hh := (hl.limit (by decide : 2 ≤ 128)).add (hn.mono hcost) (by decide)
    have he : (fun z => (S.indicator Z) z + (Sᶜ.indicator Z) z) = Z := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    simpa only [he,Z] using hh
  have hm := hu.mean (by decide)
  dsimp only [Z] at hm
  rw [integral_add hi (integrable_const a),hc,zero_add,integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  have ha := ((Bound.constant (μ:=μ) (p:=128) hm).mono_measure
    (Measure.restrict_le_self (s:=S))).capped
  simpa only [add_sub_cancel_right] using h.sub ha (by decide)

theorem west_high (hj : j < endIndex) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : WindowDistant board hj X)
    (hc : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hp : A^2*rad j < dist p.1 p.2) :
    Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ j))) 128
      (fun z => Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z) p) (Real.exp (-31*A)*H) := by
  have hf₀ := Shot.factor_pos A (rₓ) w.2.1.2.1 X
  have hu : (Shot.factor A (rₓ) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H := by
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm _ H,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh
  obtain ⟨Z,hZ,hz⟩ := hd p hp
  have hm := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  refine (((hZ.mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hz] with z h h'
  exact h' h

theorem remote_root (hj : j < endIndex)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hμ : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hd : WindowDistant board hj X)
    (hσ : Shot.factor A (rₓ) w.2.1.2.1 X ≤ Real.exp (8*A)*H)
    (hmid : OffAxis board hj X H) (h : Regime C N τ) (hmv : MovingProbes m) :
    RemoteRoot board hj X H := by
  intro hp v p hfar
  obtain ⟨L,hk,hl,hL⟩ := board.axis_form hj hp p
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans board.fit.low
  have hi := row_direction_zero board hj.le X hb L
  obtain ⟨D,hY,hD⟩ := point_price board hj L hL hb hm hh hf hn hc
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hμ
  have hz := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  let b := if dist p.1 p.2 ≤ A^2*rad j then 2*(N^(-15:ℝ)*H) else Real.exp (-31*A)*H
  let u := Real.exp (-31*A)*H
  have hv : Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ j))) 128
      (fun z => Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z) p) b := by
    unfold b
    split
    · exact (hmid p hfar (by assumption)).1
    exact west_high board hj hA hh' hd hσ p (lt_of_not_ge (by assumption))
  have ht := axis_fee hi.1 hi.2 hY hz hw'
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans (outer_charge hA (by linarith only [hn]) hh' hD))
    (hv.major (g:=fun z => L (Move.rowDirection board hj.le X z) + L (seedEntry board hj.le X)) (by
      filter_upwards [ae_restrict_mem hz] with z h'
      rw [row_direction_at board hj.le X z h',map_sub,sub_add_cancel,hl,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _))
  have hlaw := Measure.restrict_mono (Shot.later_safe (stageRoom)
    (board.level_le hj (Nat.le_succ j) h)) (le_refl ν₀)
  have hprice : b+(b+u) ≤
      if dist p.1 p.2 ≤ A^2*rad j then N^(-14:ℝ)*H else Real.exp (-17*A)*H := by
    have hN : 0 < N := by linarith
    unfold u b
    split
    · have hsmall : Real.exp (-31*A) ≤ N^(-15:ℝ) := by
        rw [Real.rpow_def_of_pos hN,Real.exp_le_exp]
        linarith only [Real.log_le_sub_one_of_pos hN,board.fit.low,hN]
      have hnext : N^(-14:ℝ) = N^(-15:ℝ)*N := by
        rw [← Real.rpow_add_one hN.ne']
        norm_num
      rw [hnext]
      have ha := mul_le_mul_of_nonneg_left hn (show 0 ≤ N^(-15:ℝ) by positivity)
      linarith only [mul_le_mul_of_nonneg_right hsmall hh',mul_le_mul_of_nonneg_right ha hh',
        show 0 ≤ N^(-15:ℝ)*H by positivity]
    have hx : 3*Real.exp (-31*A) ≤ Real.exp (-17*A) := by
      exact (mul_le_mul_of_nonneg_right (show 3 ≤ Real.exp (14*A) by
        linarith only [hA,Real.add_one_le_exp (14*A)]) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    linarith only [mul_le_mul_of_nonneg_right hx hh']
  have hr := board.fit.pos hj.le
  rw [div_eq_inv_mul]
  refine ((ht.mono hprice).mono_measure hlaw).weighted (by positivity) ?_
  have hproj : seedEntry board hj.le X = Reading.projected (seedEntry board hj.le X) :=
    sub_eq_zero.mp (projectedShift_eq board hmv hj.le X)
  filter_upwards [read_next board hj h X,ae_mono hlaw (ae_restrict_mem hz)] with z hz' hz''
  have hz₀ := row_state board hj.le X z
  rw [hz',row_direction_at board hj.le X z hz'',hproj,hk,board.site_time,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((rad j)^2)^3),←pow_mul]
  rw [hz₀]
  rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

def FreshRows (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)), ∀ (t : UnitTorus),
    GapTest board hj X (board.exactView hj hp) t H


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end