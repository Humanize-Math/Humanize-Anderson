import PaperAlignment.ShapeSweepJetLocal
import Critical.PivotRadii

/-! Payment of the final readout price with the actual grid radii,
including the rounding in the initial radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetBudget : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

open Tangent.Radii Critical.Budget RealAxis.HeatSymbol
variable {C α τ g e : ℝ}

def terminalPrice (N A τ C g : ℝ) :=
  4*(1+C)*(g*N^(-1/50:ℝ))*
    ((radius N A τ 0)/(radius N A τ (count N A τ)))^(1/4:ℝ)

theorem terminalPrice_bounds (d : Fit N A τ) (hC : 1 ≤ C) (hg : 0 < g) (hu : g ≤ 1) :
    0 ≤ terminalPrice N A τ C g ∧
    terminalPrice N A τ C g ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*A)/4) := by
  have hn := zero_lt_one.trans d.positive
  have ht := d.pos (Nat.zero_le _)
  have he := d.pos le_rfl
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hl := (d.brackets (Nat.zero_le _)).2
  rw [d.time_zero] at hl
  have hb : (radius N A τ 0)/(radius N A τ (count N A τ)) ≤
      Real.exp (-A/2 + Critical.Budget.a*A) := by
    refine (div_le_div_of_nonneg_right hl he.le).trans ?_
    rw [radius,if_neg (lt_irrefl _),← Real.exp_sub,Real.exp_le_exp]
    unfold Critical.Budget.a
    linarith only [Real.log_le_sub_one_of_pos hn,d.low,d.positive]
  have hw : g*N^(-1/50:ℝ) ≤ 1 := mul_le_one₀ hu (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos d.positive.le (by norm_num))
  unfold terminalPrice
  refine ⟨by positivity,?_⟩
  refine mul_le_mul (mul_le_of_le_one_right (by positivity) hw) ?_ (by positivity) (by positivity)
  refine (Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  ring

theorem terminal_discount (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a)
    (hA : 40 ≤ A) (hl : 32768 * (‖Lens.image‖ * (1+8/β)^2) ≤ A)
    {D : ℝ} (hd : D ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*A)/4))
    (he : C*Real.exp (-5*α*A) ≤ e) :
    D*stillPrice β (Lens.dampRate A)/time (-(-Critical.Budget.a*A))^3 +
      2*Real.exp (-A) < e := by
  have hh := still_discount (β := β) hC hα hA hl le_rfl hd
  have ha : 0 < A := by linarith
  have ht : 4 ≤ Real.exp (-5*α*A- -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [hA,mul_le_mul_of_nonneg_right hα ha.le,Real.add_one_le_exp (-5*α*A- -A)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at ht
  linarith only [hh,ht,he,mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*A)).le,
    Real.exp_pos (-A)]

end ShapeGauges
end Critical.Shield.Method.Vary
end
