import Critical.PairSourceEndpoint
import FixedMass.PhysicalMarkedMeanShape

/-! Comparison of the Euclidean lift weight with the torus metric weight
and conversion of the actual anisotropic connector bounds. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceWeightProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000



theorem weight_comparison {r : ℝ} (hr : 0 < r) (z : UnitTorus) :
    compactTorusHeatWeight 1 r 8 z ≤ ENNReal.ofReal (256 * uvScaledRelativeWeight r 8 z) := by
  obtain ⟨y,hy,hn⟩ := exists_torusLift_norm_le 1 z
  have he : squareSum y ≤ 4 * (dist z 0)^2 := by
    unfold squareSum
    calc
      _ ≤ ∑ _ : Fin 4, dist z 0 ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs,dist_zero_right]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans hn) 2
      _ = _ := by norm_num
  have h : Real.sqrt (squareSum y) ≤ 2*dist z 0 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [he]⟩
  rw [← hy,compactTorusHeatWeight_projection,hy]
  refine (iInf_le (fun k : Grid 4 => ENNReal.ofReal (heatWeight r 8 (y + gridPoint 1 k)))
    0).trans ?_
  rw [show gridPoint 1 0 = 0 by ext i; simp [gridPoint],add_zero]
  apply ENNReal.ofReal_le_ofReal
  unfold heatWeight uvScaledRelativeWeight
  rw [show (256:ℝ) = 2^8 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    have hd := div_le_div_of_nonneg_right h hr.le
    rw [mul_div_assoc] at hd
    linarith only [hd]) _

theorem joiner_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (s : ℝ), Real.exp s ≤ 1 → 2*Real.pi*Real.exp s ≤ 1 →
      JoinerCost (joiner (matrixHeat G hG) s) (Real.exp s) C := by
  obtain ⟨B,hB,h⟩ := joiner_bounds
  refine ⟨256*B,by positivity,?_⟩
  intro G hG s h₁ hπ
  obtain ⟨hK,hW⟩ := h hG s h₁ hπ
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  let H := joiner (matrixHeat G hG) s
  have hH : Continuous H := joiner_cont _ _
  let f (z : UnitTorus) := uvScaledRelativeWeight r 8 z * ‖H z‖
  have hf : Continuous f := by
    unfold f uvScaledRelativeWeight
    fun_prop
  have hf₀ (z : UnitTorus) : 0 ≤ f z :=
    mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 z)) (norm_nonneg _)
  have he : (∫ z : Fin 1 → UnitTorus, f (z 0)) = ∫ z, f z :=
    (measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)).integral_comp' f
  simp only [uvWeightedL1,uvScaledExteriorWeight_oneSlot_eq] at hW
  have hm : (∫ z, f z) ≤ B*r^2 := he.ge.trans hW
  refine ⟨hr,by positivity,hH,fun z => (hK z).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hB]) (sq_nonneg _)),?_⟩
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (256*f z) := by
      refine lintegral_mono fun z => ?_
      dsimp only [f]
      rw [← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by norm_num)
        (zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 z))),ofReal_norm_eq_enorm]
      exact mul_le_mul_right' (weight_comparison hr z) _
    _ = ENNReal.ofReal (256 * ∫ z, f z) := by
      rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
        ((hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul 256)
        (.of_forall fun z => mul_nonneg (by norm_num) (hf₀ z))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hm
      (by norm_num : (0:ℝ) ≤ 256)).trans_eq (mul_assoc _ _ _).symm)

end Critical.Shield.Alarm.Mass.Force.Mean
