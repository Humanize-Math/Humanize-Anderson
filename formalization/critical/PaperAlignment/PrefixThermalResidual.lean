import PaperAlignment.PrefixThinCost
import Critical.PairSourceSplit
import Critical.PairSourceWeight

/-! Endpoint contraction of the actual generator against the residual heat kernel, including its polynomial norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthResidualProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
variable {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

theorem peeled_at_σ (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (u : Ω) (z y : UnitTorus) :
    physicalHeatSmoothedKernel (short_time x) (V u * connector a x * V u) (z,y) =
      ∫ p : Pair, joiner_σ a x (p.1-p.2)*physicalHeatSmoothedKernel (short_time x) (V u) (z,p.1)*
        physicalHeatSmoothedKernel (short_time x) (V u) (p.2,y) := by
  rw [← h.split]
  have he : Source.raw (short_time x) (D u) =
      Source.triple (thinLink a x) (Source.raw (short_time x) (V u)) := by
    rw [h.split,thinLink_pair _ _ _ (h.symm u) (hr u)]
  have he' := congrArg (fun f : OffBall.Test => ((f (z,y):ℝ):ℂ)) he
  refine Eq.trans (physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hd u) z y).symm
    (he'.trans ?_)
  change ((∫ p, Source.integrand (Source.raw (short_time x) (V u)) (thinLink a x) (z,y) p
    ∂Source.haar : ℝ):ℂ) = _
  rw [← integral_complex_ofReal,Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Source.integrand,Source.raw,ContinuousMap.coe_mk,Complex.ofReal_mul,
    joiner_diff_σ,physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hr u)]
  ring

theorem joiner_cost_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (s : ℝ), Real.exp s ≤ 1 → 2*Real.pi*Real.exp s ≤ 1 →
      JoinerCost (joiner_σ (matrixHeat G hG) s) (Real.exp s) C := by
  obtain ⟨B,hB,h⟩ := joiner_bounds_σ
  refine ⟨256*B,by positivity,?_⟩
  intro G hG s h₁ hπ
  obtain ⟨hK,hW⟩ := h hG s h₁ hπ
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  let H := joiner_σ (matrixHeat G hG) s
  have hH : Continuous H := joiner_cont_σ _ _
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
