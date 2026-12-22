import PaperAlignment.ShapeSolveResponse

/-! The normalization at the zero vector leaves the feedback identically zero almost surely. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveIdleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fedRow_idle {U : (ℕ → Ω) → Op} (hU : U =ᵐ[ν₀] 0) (σ : ℝ) :
    fedRow p h U σ 0 =ᵐ[ν₀] 0 := by
  filter_upwards [hU] with z hz
  rw [fedRow,hz,Pi.zero_apply,add_zero]
  exact map_zero (physicalMap p h σ z)

theorem zero_scan {k i : ℕ} (hk : k ≤ endIndex) (hi : i < k)
    (hu : fedValue board (hi.le.trans hk) 0 (indices i) =ᵐ[ν₀] 0)
    (t : UnitTorus) : Even.Bound ν₀ 128 ((motionRows board 0 k i).read t) 0 := by
  let p := (stage).scheduled board.fit board.small (hi.le.trans hk)
  have he := fedRow_idle p (stageRoom) hu (rad 0)
  have hi' := integral_congr_ae he
  have hh : (motionRows board 0 k i).read t =ᵐ[ν₀] 0 := by
    filter_upwards [motionRows_eq board hk 0 hi,he] with z hz hf
    rw [hz t]
    by_cases h₁ : z ∈ board.good
    · rw [indicator_of_mem h₁]
      have h₂ : feedback board (hi.trans_le hk) 0 t z = 0 := by
        unfold feedback fedReading
        rw [hi',hf]
        simp only [Pi.zero_apply,integral_zero,sub_zero]
        simp [Shot.cubeIntegral,Shot.cubeEntry,physicalHeatSmoothedKernel]
      rw [h₂,zero_div,Shot.trim_eq (by rw [abs_zero];exact (Real.exp_pos _).le)]
      rfl
    rw [indicator_of_not_mem h₁]
    rfl
  have hm : Measurable ((motionRows board 0 k i).read t) :=
    (motionRows board 0 k i).measured.comp (measurable_const.prodMk measurable_id)
  refine ⟨le_rfl,hm.aestronglyMeasurable,?_⟩
  rw [eLpNorm_congr_ae hh,eLpNorm_zero]
  exact bot_le

theorem fedValue_idle {k : ℕ} (hk : k ≤ endIndex) (l : ℕ) :
    fedValue board hk 0 l =ᵐ[ν₀] 0 := by
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let u := shapeMotion board hk 0
    let b := Board.scan (motionRows board 0 k) N τ k
    have he : Even.Bound ν₀ 128 (u.perturb.average (u.offset : Measure UnitTorus))
        (annularGain A 64*0) :=
      b.average_even W ((stageRoom).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
        (u.pairs.stencil (endLevel)) (by decide:(64:ℕ)≠0) (le_refl 0)
        (fun i t => zero_scan board hk i.1.1.isLt
          (ih i.1.1 i.1.1.isLt (i.1.1.isLt.le.trans hk) _) (place i t))
    have hz := (eLpNorm_eq_zero_iff (p:=((128:ℕ):ℝ≥0∞)) he.measured (by simp)).mp
      (le_zero_iff.mp (by simpa using he.upper))
    filter_upwards [hz] with z hz
    change normalization A (rad 0) w.2.1.2.1 0 •
      ((stageRoom).jointRate (coord ((endLevel)+1)) l z
        (u.perturb.average (u.offset : Measure UnitTorus) z)) = 0
    rw [hz,Pi.zero_apply,map_zero,smul_zero]

end ShapeGauges
end Critical.Shield.Method.Vary
end
