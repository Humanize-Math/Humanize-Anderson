import Critical.TransitArcSwitchMoment
import Critical.TransitArcFixedPlane


noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance arcProbeBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}



open TwoLoop.Return LinearFlow Method.Vary.Gauge
variable {k : Grid 4} {η τ : ℝ}

theorem factor_small (hk : lowProbe k) : Shield.Spatial.planeFactor k ≤ 200 := by
  have he : Meter.refSymbol 0 k = massiveFrequency 1 k := by
    rw [Meter.refSymbol,show G (0,0,0) = 1 by ext i j; simp [G],Modes.matrixSymbol_one]
  rw [Shield.Spatial.planeFactor,he]
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + (1 + squareSum (periodicFrequency 1 (Difference.direction i j))) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + (1 + squareSum (periodicFrequency 1 (Difference.direction i j))) ≤ _
    linarith only [Difference.direction_bound i j]

theorem Solution.fixedPlane_bound (hy : Solution a i t y) (hk : lowProbe k)
    (w : Space Ω) : ‖Shield.Spatial.fixedPlane k y w‖ ≤ 400/β := by
  have hp := q.beta
  by_cases hn : Screen.Near y.a β ∧ β ≤ 1
  · let e := torusOperatorMode 1 k
    have hu : ‖y.fixedG w e‖ ≤ y.S/(β/2) := by
      refine ((y.fixedG w).le_opNorm _).trans ?_
      unfold e
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one k,mul_one]
      exact (y.fixed_spec hn.1 hn.2 w).2
    have hf := (Shield.Spatial.planeFactor_bound k y.positive hy.short).trans (factor_small hk)
    rw [norm_mul,Complex.norm_real (y.S),Real.norm_of_nonneg y.positive.le] at hf
    rw [Shield.Spatial.fixedPlane,Meter.marked,norm_smul]
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hf]) hp.le
  rw [Shield.Spatial.fixedPlane,Meter.marked,Contact.fixedG,dif_neg hn,
    ContinuousLinearMap.zero_apply,smul_zero,norm_zero]
  positivity

theorem charge_at_earlier {U : Space Ω → UnitTorusL2} (hβ : β ≤ η) (hm : 0 ≤ M)
    (hh : ∀ z, ‖U z‖ ≤ C)
    (h : ∀ t : ℝ, 0 < t → τ ≤ 9*t → 24*Real.sqrt t ≤ 1/2 →
      GoodRMS (supply P) U t β M) :
    Chargeable (supply P) U τ C η M := by
  refine .inr ⟨hh,?_⟩
  intro t ht hv hu
  obtain ⟨E,he,hp,ha⟩ := h t ht hv hu
  refine ⟨E,he,hp,fun z hz x => (ha z hz x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hβ hm) (by norm_num))) (by positivity)

end Critical.Shield.Reset
