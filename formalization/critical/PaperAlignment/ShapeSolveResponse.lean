import PaperAlignment.ShapeSolveSource
import PaperAlignment.ShapeSolveCoord
import PaperAlignment.ShapeSolvePath
import Critical.AnnulusEvenResponse

/-! A uniform moment estimate for the actual clipped response. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveResponseOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000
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
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

private theorem row_ceiling (Y : Shot.Row Ω A) (t : UnitTorus) :
    Even.Bound ν₀ 128 (Y.read t) (Real.exp (10*A)) := by
  have hm : Measurable (Y.read t) := Y.measured.comp (measurable_const.prodMk measurable_id)
  refine ⟨(Real.exp_pos _).le,hm.aestronglyMeasurable,?_⟩
  have he : ∀ᵐ z ∂ν₀, ‖Y.read t z‖ ≤ Real.exp (10*A) :=
    .of_forall fun z => by rw [Real.norm_eq_abs]; exact Y.bound t z
  simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
    (eLpNorm_le_of_ae_bound (p:=((128:ℕ):ℝ≥0∞)) he)

theorem fedValue_cap {k : ℕ} (hk : k ≤ endIndex) (X : Bloc) (hc : 0 ≤ C)
    (hg : ∀ l ≤ F.grid.k, (Room.motionBudget (stage):ℝ)*
      ‖(stageRoom).combined (coord (endLevel+1)) l‖ ≤ C)
    (l : ℕ) (hl : l ≤ F.grid.k) :
    Even.Capped ν₀ 128 (fedValue board hk X l)
      (‖scanScale X‖*C*(annularGain A 64*Real.exp (10*A))) := by
  let c := scanScale X
  let u := shapeMotion board hk X
  let b := Board.scan (motionRows board X k) N τ k
  have he : Even.Bound ν₀ 128 (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A 64*Real.exp (10*A)) :=
    b.average_even W ((stageRoom).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) (by decide:(64:ℕ)≠0) (Real.exp_pos _).le
      (fun i t => row_ceiling (motionRows board X k i.1.1) (place i t))
  have hr : ∀ᵐ z ∂ν₀, ‖fedValue board hk X l z‖ ≤
      ‖c‖*C*‖u.perturb.average (u.offset : Measure UnitTorus) z‖ := by
    refine .of_forall fun z => ?_
    change ‖c • u.response l z‖ ≤ _
    rw [_root_.norm_smul c (u.response l z),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((((stageRoom).jointRate (coord (endLevel+1)) l z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((stageRoom).jointRate_bound (coord (endLevel+1)) hl z).trans (hg l hl))
        (norm_nonneg _))) (norm_nonneg _)
  exact he.capped.weighted (mul_nonneg (norm_nonneg _) hc) hr

theorem fedValue_price {k : ℕ} (hk : k ≤ endIndex) (X : Bloc)
    (hu : annularGain A 64 ≤ Real.exp (13*A))
    (hg : ∀ l ≤ F.grid.k, (Room.motionBudget (stage):ℝ)*
      ‖(stageRoom).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (hr : ‖scanScale X‖ ≤ Real.exp (13*A)*H)
    (l : ℕ) (hl : l ≤ F.grid.k) :
    Even.Capped ν₀ 128 (fedValue board hk X l)
      (Real.exp ((historyExponent m+52)*A)*H) := by
  have hc : 0 ≤ (β/2)^2 * Shot.speed m A := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hb : (β/2)^2 ≤ 1 := by nlinarith only [board.small,q.beta]
  have hx : (β/2)^2 * Shot.speed m A ≤ Shot.speed m A :=
    mul_le_of_le_one_left (Real.exp_pos _).le hb
  refine (fedValue_cap board hk X hc hg l hl).mono ?_
  refine (mul_le_mul (mul_le_mul hr hx hc ((norm_nonneg _).trans hr))
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (mul_nonneg (annularGain_nn _ _) (Real.exp_pos _).le)
    (mul_nonneg ((norm_nonneg _).trans hr) (Real.exp_pos _).le)).trans_eq ?_
  unfold Shot.speed
  rw [mul_right_comm _ H,mul_right_comm _ H,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  ring_nf

end ShapeGauges
end Critical.Shield.Method.Vary
end
