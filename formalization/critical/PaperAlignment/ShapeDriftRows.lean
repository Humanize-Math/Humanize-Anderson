import PaperAlignment.ShapeDriftLive
import Critical.TransitArcGreenRows
import Critical.TransitArcGreenRisk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def driftReport (hj : j < endIndex) (X : Bloc) (p : PT) (z : ℕ → Ω) :=
  Reading.report (cell₀ j).positive ((restart₀ hj X).past z) p

theorem driftReport_meas (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) (p : PT) :
    AEStronglyMeasurable (driftReport board hj X p) (μ₀) := by
  have hf : Continuous (fun T => Reading.report (cell₀ j).positive T p) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hf.comp_aestronglyMeasurable (physical_old_mem board hj hr X).1

theorem drift_image (hj : j < endIndex) (X : Bloc) (p : PT) :
    (fun z => Green.image (board.site (j:=j+1) hj) (board.site hj.le) z
      ((restart₀ hj X).past z) p) =
      (d₀).sample (j+1) X p + (restart₀ hj X).jump p := by
  rw [←drift_cell board (i:=j+1) hj,←drift_cell board hj.le]
  let r := restart₀ hj X
  funext z
  rw [Pi.add_apply, r.sample p z]
  exact Green.image_restart r.same z r.tangent (r.insertion z) (r.incoming z) p

def DriftRare (hj : j < endIndex) (X : Bloc) (H κ : ℝ) : Prop :=
  ∀ p : PT,
    let ν := (μ₀).restrict (board.greenFailure hj κ p)
    (∀ u:PT, Capped ν 128 (driftReport board hj X u) (N^(-1/5:ℝ)*H/2)) ∧
    Capped ν 128 ((d₀).sample (j+1) X p) (N^(-1/5:ℝ)*H/2)

theorem drift_from_rows {κ : ℝ} (hj : j < endIndex) (hr : Regime C N τ) (hH : 0 ≤ H)
    (hprev : ∀ u, Bound (μ₀) 128 (driftReport board hj X u) (N^(1/100:ℝ)*H))
    (hJ : ∀ p, eLpNorm ((restart₀ hj X).jump p) 128 (μ₀) ≤
      ENNReal.ofReal (N^(-1/5:ℝ)*H/2))
    (h : DriftRare board hj X H κ) : DriftReadings board hj X H κ := by
  have hn := zero_lt_one.trans board.fit.positive
  have ht (u : PT) : driftReport board hj X u = fun z =>
      Reading.report (board.site hj.le).positive ((restart₀ hj X).past z) u :=
    congrArg (fun a : Contact (ℕ → Ω) β =>
      fun z => Reading.report a.positive ((restart₀ hj X).past z) u) (drift_cell board hj.le)
  refine ⟨?_,?_⟩
  · intro u
    rw [←ht u]
    exact hprev u
  intro p ν
  obtain ⟨hu,he⟩ := h p
  refine ⟨?_,?_⟩
  · intro u
    rw [←ht u]
    have hh := (hu u).bound ((hprev u).measured.mono_measure Measure.restrict_le_self)
    exact hh.mono (by linarith only [hh.pos])
  rw [drift_image board hj X p]
  have hj' : Bound (μ₀) 128 ((restart₀ hj X).jump p) (N^(-1/5:ℝ)*H/2) :=
    ⟨by positivity,((physical_admissible board hj hr X).insertion p).1,
      by simpa only [Nat.cast_ofNat] using hJ p⟩
  have hv := (he.bound ((physical_sample_meas board (i:=j+1) hj X p).mono_measure
    Measure.restrict_le_self)).add (hj'.mono_measure Measure.restrict_le_self) (by decide)
  rwa [add_halves] at hv

theorem drift_early {D : ℕ} {κ : ℝ}
    (hj : j < endIndex) (hr : Regime C N τ) (hH : 0 ≤ H) (hn : 2 ≤ N)
    (hR : greenRisk N A ≤ Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A)))
    (hfail : ∀ p, (ν₀).real (board.greenFailure hj κ p) ≤ greenRisk N A)
    (he : ∀ u, Capped (μ₀) 256 (driftReport board hj X u) (A^D*H) ∧
      Capped (μ₀) 256 ((d₀).sample (j+1) X u) (A^D*H)) :
    DriftRare board hj X H κ := by
  letI : IsFiniteMeasure (μ₀) := isFiniteMeasure_of_le _ ((d₀).le (j+1))
  intro p ν
  have hm : (μ₀).real (board.greenFailure hj κ p) ≤
      Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A)) :=
    (ENNReal.toReal_mono (measure_ne_top (Seed.product P : Measure (ℕ → Ω)) _)
      ((d₀).le (j+1) _)).trans ((hfail p).trans hR)
  refine ⟨fun u => ?_,?_⟩
  · exact (early_shorten hn board.fit.low hH
      ((he u).1.bound (driftReport_meas board hj hr X u)) hm).capped
  · exact (early_shorten hn board.fit.low hH
      ((he p).2.bound (physical_sample_meas board (i:=j+1) hj X p)) hm).capped

end ShapeGauges
end Critical.Shield.Method.Vary
end
