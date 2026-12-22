import PaperAlignment.EarlierJumps

/-! A single exponential gain for the initial and all intermediate insertions. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

variable {γ η J L' d : ℝ} {T : Op}

theorem earlier_gain_bound (hr : 0 < r) (hR : 0 ≤ R) (hS : 0 < S)
    (hη : η ≤ δ/10) (hγ : η ≤ γ) (hJ : 0 ≤ J) (hT : S*‖T‖ ≤ L)
    (hK : S*K ≤ J*Real.exp (-(γ*(R/r)))) :
    S*earlierGain r R δ T K ≤ (L+2*J)*Real.exp (-(η*(R/r))) := by
  have hn := div_nonneg hR hr.le
  have hp := (mul_nonneg hS.le (norm_nonneg T)).trans hT
  have h₁ : Real.exp (-(δ*(R/r/10))) ≤ Real.exp (-(η*(R/r))) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (by
      linarith only [mul_le_mul_of_nonneg_right hη hn]))
  have h₂ : Real.exp (-(γ*(R/r))) ≤ Real.exp (-(η*(R/r))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hγ hn))
  rw [earlierGain,mul_add,←mul_assoc,add_mul,mul_left_comm S 2, mul_assoc 2]
  exact add_le_add (mul_le_mul hT h₁ (Real.exp_pos _).le hp)
    (mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left h₂ hJ)) (by norm_num))

def initialCost (β C V J Y : ℝ) :=
  (2*Reading.pulseCost/β+C)*C*((8*(β+V+1)+Y)/β)*(2*V+2*J)+C^2*Y

theorem earlier_bill_bound {V Y D' : ℝ} (hb : 0 < β) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hY : 0 ≤ Y)
    (hF : 0 ≤ d) (h₁ : S*K ≤ (2*V+2*J)*D) (h₂ : S*L ≤ Y*D')
    (h₃ : d ≤ ((8*(β+V+1)+Y)/β)*L') (h₄ : 0 ≤ D)
    (h₅ : D' = L'*D) :
    earlierBill C β S d K L ≤ initialCost β C V J Y * L' * D := by
  have hp := Reading.pulseCost_nn
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hF)
    (show 0 ≤ (2*Reading.pulseCost/β+C)*C by positivity)
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (2*V+2*J)*D))
    (show 0 ≤ (2*Reading.pulseCost/β+C)*C by positivity)
  have h' := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
  unfold earlierBill initialCost
  rw [h₅] at h'
  linarith only [h.trans he,h']

end Critical.Shield.Method.Vary.Gauge.Board