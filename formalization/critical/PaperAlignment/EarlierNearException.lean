import PaperAlignment.EarlierNearSquare

/-! One-sided comparison costs if either sample is exceptional. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

variable {K₀ : ℝ}


open scoped ENNReal
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {E : Set α} {D : ℝ}


theorem earlier_exception_budget [IsFiniteMeasure μ] {Z : α → ℂ}
    (hA : 1 ≤ A) (hH : 0 < H) (hK : 6*(K₀+2) ≤ historyExponent m) (hE : MeasurableSet E)
    (hp : μ.real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hZ : Capped μ 256 Z (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    ∃ U : α → ℝ, Bound μ 128 U (6*(Real.exp (-K₀*A)*H)) ∧
      (∀ z, 0 ≤ U z) ∧ ∃ t : ℝ, ∀ᵐ z ∂μ, ‖Z z‖ ≤ U z + t ∧ (z ∈ E → ‖Z z‖ + t ≤ U z) := by
  let f := frozenExponent q m.H K
  let T := Real.exp (3*f*A)*H
  let R := Real.exp (-K₀*A)*H
  have ha := zero_lt_one.trans_le hA
  have ht : 0 < T := by unfold T; positivity
  have he : historyExponent m + 61 ≤ f := frozenExponent_history m K
  have h₁ : 2-4*f+3*f ≤ -K₀ := by linarith only [he,hK,historyExponent_nonneg m]
  have h₂ : -(3*f)+2*(historyExponent m+56) ≤ -K₀ := by
    linarith only [he,hK,historyExponent_nonneg m]
  obtain ⟨V,hV,hv⟩ := hZ
  let U z := T⁻¹ * ‖V z‖^2
  have hU : Bound μ 128 U (4*R) := by
    refine ((earlier_moment_square V hV).scale T⁻¹).mono ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    unfold T R
    calc
      _ = 4*(Real.exp ((-(3*f)+2*(historyExponent m+56))*A)*H) := by
        rw [add_mul (-(3*f)),neg_mul,mul_assoc (2:ℝ) (historyExponent m+56),Real.exp_add,Real.exp_neg,
          show Real.exp (2*((historyExponent m+56)*A)) = Real.exp ((historyExponent m+56)*A)^2 by
            rw [two_mul,Real.exp_add,sq]]
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ ha.le)) hH.le) (by norm_num)
  let W z := 2*T * (E.indicator (fun _ => (1:ℝ)) z)
  have hW : Bound μ 128 W (2*R) := by
    refine ((earlier_moment_indicator hA hE hp).scale (2*T)).mono ?_
    rw [Real.norm_of_nonneg (by positivity)]
    unfold T R
    rw [mul_assoc,mul_right_comm _ H,←Real.exp_add,←add_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by change 3*f + (2-4*f) ≤ -K₀; linarith only [h₁]) ha.le)) hH.le)
      (by norm_num)
  have hn (z) : 0 ≤ U z := by unfold U; positivity
  have hw (z) : 0 ≤ W z := mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) z)
  refine ⟨_,(hU.add hW (by decide)).mono (show 4*R+2*R ≤ 6*R by linarith),
    fun z => add_nonneg (hn z) (hw z),T,?_⟩
  filter_upwards [hv] with z hz
  have hu : ‖Z z‖ ≤ U z + T := by
    have hu : ‖Z z‖ ≤ ‖V z‖ := hz.trans (le_abs_self _)
    change ‖Z z‖ ≤ T⁻¹ * ‖V z‖^2 + T
    rw [←sub_le_iff_le_add,←div_eq_inv_mul,le_div_iff₀ ht]
    nlinarith only [sq_nonneg (‖V z‖-T),mul_le_mul_of_nonneg_right hu ht.le,mul_nonneg (norm_nonneg (V z)) ht.le]
  refine ⟨by linarith only [hu,hw z],?_⟩
  intro h
  dsimp only [W]
  rw [Set.indicator_of_mem h,mul_one]
  linarith only [hu]

end Board
end Gauge
end Critical.Shield.Method.Vary