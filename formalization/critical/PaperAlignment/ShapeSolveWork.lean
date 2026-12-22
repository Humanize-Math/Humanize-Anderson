import PaperAlignment.ShapeSolveAgenda
import PaperAlignment.ShapeSolveFirst
import PaperAlignment.ShapeChordFirstApplied

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveWorkOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Origin
variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

theorem work_box (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    {τ M : ℝ} (board : Board (F.pinned r₀) (-A,x,0) A τ M),
    (-A,x,0) ∈ Plate β J A → x.2.1^2 * A ≤ 64 → (F.pinned r₀).FreeLevel x →
    board.Pulses →
    let T := (shapeSensor board.room board.fit board.small (upperValue board)).rows
    ∀ {a b : ℝ} {Y : MatrixData},
    Centered T (Real.exp A) (K*(x.2.1^2)^2) (K/200*x.2.1^2) a b Y →
    |a| ≤ A ∧ |b| ≤ A ∧ ‖Y‖ ≤ A := by
  obtain ⟨C,hC,h⟩ := first_box W φ ψ m B J hu
  let L := max K C
  have hL : 0 < L := hC.trans_le (le_max_right _ _)
  have hk : K ≤ L := le_max_left _ _
  filter_upwards [h L (le_max_right _ _),eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop L,grows.eventually (eventually_ge_atTop (1:ℝ))]
    with A hb hA hm hr F r₀ x τ M board hp hq hf hc T a b Y ht
  have hA' : 1 ≤ A := by linarith only [hA]
  have hg : x.2.1^2 ≤ 1 :=
    le_of_mul_le_mul_right (hq.trans (by simpa only [one_mul] using hA)) (zero_lt_one.trans_le hA')
  have hv := ht.variance.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  have hz := ht.kinetic.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 200)) (sq_nonneg _))
  obtain ⟨ha,he⟩ := board.first_probe hf hc
  have he' := he.trans (Real.exp_le_exp.mpr (show -100*A ≤ -A by linarith only [hA]))
  have h₀ := (hb board.room board.fit (upperValue board) hp hq ha he' a b Y hv hz ht.mass).1
  refine ⟨h₀.trans ?_,hv.trans ?_,hz.trans ?_⟩
  · rw [show (-79:ℤ) = -((79:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hr)).trans hA'
  · exact (mul_le_of_le_one_right hL.le (pow_le_one₀ (sq_nonneg _) hg)).trans hm
  exact (mul_le_of_le_one_right (by positivity) hg).trans (by linarith only [hL,hm])

end ShapeGauges
end Critical.Shield.Method.Vary
end
