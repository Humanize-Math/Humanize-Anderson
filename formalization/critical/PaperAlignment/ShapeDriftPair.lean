import PaperAlignment.ShapeSolveAgenda
import Critical.SpatialRestartGreenLive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftPairOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem drift_cell {i : ℕ} (hi : i ≤ endIndex) :
    cell₀ i = board.site hi := by
  simp only [shapeCell,Board.site,min_eq_left hi]

theorem drift_measure {i : ℕ} (hi : i ≤ endIndex) :
    (d₀).law i = board.pointLaw i := by
  change (ν₀).restrict ((stageRoom).safe (indices (min i (endIndex)))) = _
  rw [min_eq_left hi]
  rfl

theorem drift_eval (hj : j < endIndex) (X : Bloc) (x : PT) :
    (restart₀ hj X).drift x = fun z =>
      Reading.drift (board.site (j:=j+1) hj) (board.site hj.le) z ((restart₀ hj X).past z) x := by
  rw [← drift_cell board (i:=j+1) hj,← drift_cell board hj.le]
  rfl

def DriftReadings (hj : j < endIndex) (X : Bloc) (H κ : ℝ) : Prop :=
  let a := board.site (j:=j+1) hj
  let b := board.site hj.le
  let V := (restart₀ hj X).past
  let μ := μ₀
  (∀ u:PT, Bound μ 128 (fun z=> Reading.report b.positive (V z) u) (N^(1/100:ℝ)*H)) ∧
  ∀ p : PT,
    let ν := μ.restrict (board.greenFailure hj κ p)
    (∀ u:PT, Bound ν 128 (fun z=> Reading.report b.positive (V z) u) (N^(-1/5:ℝ)*H)) ∧
    Bound ν 128 (fun z=> Green.image a b z (V z) p) (N^(-1/5:ℝ)*H)

theorem drift_paid (hj : j < endIndex) (hr : Regime C N τ) (hm : 0 ≤ H)
    (hl : 2*rad j ≤ rad (j+1)) (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    (hn : 800 ≤ N) (scheme : Green.Scheme β heatCost) (hg : Green.Ready scheme N)
    (tr : DriftReadings board hj X H scheme.κ)
    {E T : ℝ} (hE : E ≤ 1) (hE₀ : 0 ≤ E) (he : E*T ≤ N^(-1/5:ℝ)*H)
    (hT : Bound (μ₀) 128 (fun z=> (board.site hj.le).S*‖(restart₀ hj X).past z‖) T)
    (hq : ∀ p : PT, ∀ᵐ z ∂(μ₀).restrict (board.greenFailure hj scheme.κ p)ᶜ,
      ∀ x∈({p.1,p.2}: Set UnitTorus),
        Green.Small (board.site (j:=j+1) hj) (board.site hj.le) z x
          (Real.exp (-(board.site (j:=j+1) hj).s)) scheme.κ scheme.L (N^(-1/3:ℝ)) E)
    (x : PT) :
    eLpNorm ((restart₀ hj X).drift x) 128 (μ₀) ≤ ENNReal.ofReal (Sensor.reserve N H) := by
  obtain ⟨hf,hq'⟩ := tr
  obtain ⟨hr₀,hi⟩ := hq' x
  let a := board.site (j:=j+1) hj
  let b := board.site (j:=j) hj.le
  have h₄ : 4*b.S ≤ a.S := by
    dsimp only [a,b]
    rw [board.site_time,board.site_time,show (4:ℝ) = 2^2 by norm_num,←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (board.fit.pos hj.le).le) hl 2
  have hu' : a.S/b.S ≤ N^(1/10000:ℝ) := by
    dsimp only [a,b]
    rwa [board.site_time,board.site_time]
  have hp := Real.rpow_nonneg (zero_le_one.trans hg.1) (-1/3:ℝ)
  letI : IsFiniteMeasure (μ₀) := isFiniteMeasure_of_le _ ((d₀).le (j+1))
  have hme := ((physical_admissible board hj hr X).green x).1
  rw [drift_eval board hj X x] at hme ⊢
  have hc := Green.blended scheme (stageRoom).cube (a:=a) (b:=b) rfl
    (board.site_ref hj) (board.site_pair hj)
    (board.green_slender hn hj) h₄ (board.green_prepared hj) x hp hE hE₀
    (physical_old_mem board hj hr X).1 hme hT hf (board.greenFailure_meas hj scheme.κ x)
    (hq x) hr₀ hi
  have ht := (hc.mono (Green.budget scheme hg (div_nonneg a.positive.le b.positive.le) hu' hm he)).upper
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at ht
  exact ht

end ShapeGauges
end Critical.Shield.Method.Vary
end
