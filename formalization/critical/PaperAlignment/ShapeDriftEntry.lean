import PaperAlignment.ShapeDriftRows
import PaperAlignment.ShapeSolveScalableHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftEntryOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "e" => torusOperatorMode 1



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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even


variable {i : ℕ}

def driftColumn (hj : j < endIndex) (hi : i ≤ j+1) (X : Bloc) (z : ℕ → Ω) :=
  sandwich (board.site (hi.trans hj)) z (forward (rad 0) w.2.1.2.1 X).2.1
    (integratedPath board hj X z (indices i))

def driftEntry (hj : j < endIndex) (hi : i ≤ j+1) (X : Bloc) (p : PT) (z : ℕ → Ω) :=
  Reading.report (board.site (hi.trans hj)).positive (driftColumn board hj hi X z) p

theorem driftEntry_lower (hj : j < endIndex) (X : Bloc) (p : PT) :
    driftEntry board hj (Nat.le_succ j) X p = driftReport board hj X p := by
  funext z
  unfold driftEntry driftColumn
  rw [← (physical_endpoints board hj X z).2]
  exact congrArg (fun a : Contact (ℕ → Ω) β =>
    Reading.report a.positive (sandwich a z (restart₀ hj X).tangent ((restart₀ hj X).incoming z)) p)
    (drift_cell board hj.le).symm

theorem driftEntry_upper (hj : j < endIndex) (X : Bloc) (p : PT) :
    driftEntry board hj (i:=j+1) le_rfl X p = (d₀).sample (j+1) X p := by
  funext z
  unfold driftEntry driftColumn
  rw [← (physical_endpoints board hj X z).1]
  exact congrArg (fun a : Contact (ℕ → Ω) β =>
    Reading.report a.positive (sandwich a z (restart₀ hj X).tangent ((restart₀ hj X).insertion z)) p)
    (drift_cell board (i:=j+1) hj).symm

theorem drift_law_le (hj : j < endIndex) (hr : Regime C N τ) (hi : i ≤ j+1) :
    (μ₀) ≤ (ν₀).restrict ((stageRoom).safe (indices i)) := by
  rw [drift_measure board (i:=j+1) hj]
  exact Measure.restrict_mono (Shot.later_safe (stageRoom) (board.level_le hj hi hr)) le_rfl

theorem driftColumn_high (hj : j < endIndex) (hr : Regime C N τ) (hi : i ≤ j+1)
    (hh : ShapeScalable256 board X H c) :
    Capped (μ₀) 256 (driftColumn board hj hi X)
      ((4/β^2 / (board.site (hi.trans hj)).S)*
        (kineticCost (stage)*‖forward (rad 0) w.2.1.2.1 X‖+
        (Real.exp (c*A)*H+Real.exp (c*A)*H))) := by
  let v := forward (rad 0) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := (stage).scheduled board.fit board.small (hi.trans hj)
  have hs : (board.site (hi.trans hj)).S ≤ 1 :=
    under ((board.radius_upper (hi.trans hj)).trans (by linarith only [(stage).pos]))
  have hp := (board.site (hi.trans hj)).positive
  have ht : Capped (μ₀) 256 (inputJet (stageRoom) (rad 0) X (indices i))
      (Real.exp (c*A)*H) := by
    refine ((hh.2.1 (indices i) p.bound).capped.mono_measure ((d₀).le (j+1))).major ?_
    filter_upwards [ae_mono (drift_law_le board hj hr hi)
      (ae_restrict_mem ((stageRoom).safe_meas p.bound))] with z hz
    rw [Set.indicator_of_mem hz]
  have hu := (hh.2.2 hj (indices i) p.bound).mono_measure ((d₀).le (j+1))
  obtain ⟨Y,hY,hy⟩ := ht.add hu (by decide)
  have he := mul_nonneg (kineticCost_nn (stage)) (norm_nonneg v)
  have hc := (Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀) (p:=256)).mono_measure ((d₀).le (j+1))
  have hs' := (hc.add hY (by decide)).scale (4/β^2/(board.site (hi.trans hj)).S)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/(board.site (hi.trans hj)).S)] at hs'
  refine ⟨_,hs',?_⟩
  filter_upwards [hy] with z hz
  change ‖driftColumn board hj hi X z‖ ≤ (4/β^2 / (board.site (hi.trans hj)).S) *
    (kineticCost (stage)*‖v‖ + Y z)
  refine (Reading.sandwich_budget (board.site (hi.trans hj)) z hs
    ((stageRoom).bounded p.bound (restore W z)) v.2.1
      (integratedPath board hj X z (indices i))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn (stage))) hz) (by positivity)

private theorem drift_high_scale {u v c d t : ℝ} (ha : 2 ≤ A) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : u*v ≤ Real.exp A)
    (hh : 0 ≤ H) (hd : d ≤ Real.exp ((c+52)*A)*H) :
    u*t*(v/t*(d+(Real.exp ((c+52)*A)*H+Real.exp ((c+52)*A)*H))) ≤ Real.exp ((c+54)*A)*H := by
  let Y := Real.exp ((c+52)*A)*H
  have hh' : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le hh
  have he : 3 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  rw [←mul_assoc (u*t),show u*t*(v/t) = u*v by field_simp; ring]
  calc
    _ ≤ u*v*(3*Y) := mul_le_mul_of_nonneg_left (by unfold Y;linarith only [hd]) (mul_nonneg hu hv)
    _ ≤ Real.exp A*(Real.exp A*Y) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_right he hh') (by positivity) (Real.exp_pos _).le
    _ = _ := by
      unfold Y
      rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
      congr 2
      ring

theorem driftEntry_high (hj : j < endIndex) (hr : Regime C N τ) (hi : i ≤ j+1)
    (ha : (stage).Account (Real.exp (2*A)))
    (hR : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hh : ShapeScalable256 board X H (historyExponent m+52))
    (hf : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (p : PT) :
    Capped (μ₀) 256 (driftEntry board hj hi X p) (Real.exp ((historyExponent m+54)*A)*H) := by
  have hp := (stage).pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost (stage) ≤ Real.exp ((historyExponent m + 11)*A) := by
    have hu := Board.bill_price ha
      (by linarith only [historyExponent_nonneg m] : 10 ≤ historyExponent m + 10)
    rw [show historyExponent m + 10 + 1 = historyExponent m + 11 by ring] at hu
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans hu
  have hz : kineticCost (stage)*‖forward (rad 0) w.2.1.2.1 X‖ ≤
      Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  have hY := driftColumn_high board hj hr hi hh
  have hu := Reading.report_bound.choose_spec.1
  have ht := (board.site (hi.trans hj)).positive
  have hs : (board.site (hi.trans hj)).S ≤ 1 :=
    under ((board.radius_upper (hi.trans hj)).trans (by linarith only [hp]))
  refine Capped.mono (hY.weighted (mul_nonneg hu ht.le) ?_) ?_
  · exact .of_forall fun z => Reading.report_bound.choose_spec.2 ht hs _ _
  exact drift_high_scale (by linarith only [(stage).large]) ht hu (by positivity) hR hy hz

theorem drift_pair_high (hj : j < endIndex) (hr : Regime C N τ)
    (ha : (stage).Account (Real.exp (2*A)))
    (hR : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hh : ShapeScalable256 board X H (historyExponent m+52))
    (hf : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (p : PT) :
    let T := Real.exp ((historyExponent m+54)*A)*H
    Bound (μ₀) 256 (driftReport board hj X p) T ∧
    Bound (μ₀) 256 ((d₀).sample (j+1) X p) T := by
  have hl := driftEntry_high board hj hr (Nat.le_succ j) ha hR hh hf p
  have hu := driftEntry_high board hj hr (i:=j+1) le_rfl ha hR hh hf p
  rw [driftEntry_lower] at hl
  rw [driftEntry_upper] at hu
  exact ⟨hl.bound (driftReport_meas board hj hr X p),hu.bound (physical_sample_meas board hj X p)⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end
