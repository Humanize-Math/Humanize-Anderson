import PaperAlignment.EarlierRateLayers
import PaperAlignment.EarlierModulus

/-! A common exponent for raw, selected and compressed comparisons. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Room
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierProbeModulusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {γ η α δ κ r R U A T ξ t : ℝ}

def earlierDecayFloor (δ A u : ℝ) := Real.exp (-(min (δ*u) A))

theorem earlier_decay_floor (hr : 0 < r) (hR : 0 ≤ R) (hu : R ≤ U) (hT : 0 ≤ T)
    (hγ : δ ≤ γ) (hη : δ ≤ η) (hα : δ ≤ α/4) (hd : 0 < δ)
    (hξ : 22 ≤ ξ) (hA : 0 ≤ A) (ht : Real.exp (-(6*A)) ≤ t) :
    let E := (T+1)*earlierDecayFloor δ A (R/r)
    let c := earlierRateScale α ξ A (U/4/r)
    T*Real.exp (-(η*(U/r))) ≤ E ∧ Real.exp (-(γ*(R/r))) ≤ E ∧
      1/c ≤ E ∧ Real.exp (-ξ*A) ≤ t*E := by
  intro E c
  have he : earlierDecayFloor δ A (R/r) ≤ E :=
    le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left hT)
  have h₀ := div_nonneg hR hr.le
  have h₁ := div_le_div_of_nonneg_right hu hr.le
  have hh : Real.exp (-A) ≤ earlierDecayFloor δ A (R/r) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  refine ⟨mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity : 0 ≤ T+1),
    le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he,le_trans ?_ he,?_⟩
  · exact (min_le_left _ _).trans (mul_le_mul hη h₁ h₀ (hd.trans_le hη).le)
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hγ h₀)
  · rw [one_div]
    unfold c earlierRateScale earlierDecayFloor
    rw [←Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    refine le_min ?_ ((min_le_right _ _).trans (le_mul_of_one_le_left hA (by linarith only [hξ])))
    rw [show α*(U/4/r) = α/4*(U/r) by ring]
    exact (min_le_left _ _).trans (mul_le_mul hα h₁ h₀ (hd.trans_le hα).le)
  refine le_trans ?_ (mul_le_mul ht (hh.trans he) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ht))
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ hA,hA]

theorem earlier_gain_floor {S L J D : ℝ} {Y : UnitTorusOperator}
    (hr : 0 < r) (hR : 0 ≤ R) (hS : 0 < S) (hδ : δ ≤ κ/10)
    (hJ : 0 ≤ J) (hT : S*‖Y‖ ≤ L)
    (hK : S*D ≤ J*earlierDecayFloor δ A (R/r)) :
    S*earlierGain r R κ Y D ≤ (L+2*J)*earlierDecayFloor δ A (R/r) := by
  have h₁ : Real.exp (-(κ*(R/r/10))) ≤ earlierDecayFloor δ A (R/r) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ((min_le_left _ _).trans ?_))
    linarith only [mul_le_mul_of_nonneg_right hδ (div_nonneg hR hr.le)]
  rw [earlierGain,mul_add,←mul_assoc,add_mul,mul_left_comm S 2, mul_assoc 2]
  exact add_le_add (mul_le_mul hT h₁ (Real.exp_pos _).le
    ((mul_nonneg hS.le (norm_nonneg _)).trans hT))
    (mul_le_mul_of_nonneg_left hK (by norm_num))

end Critical.Shield.Method.Vary.Gauge.Board