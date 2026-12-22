import Critical.ShortCubicRates

/-! Bilinear form of the partially unsmoothed anisotropic connector.
The two removed heat factors each have time r²/16. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}

private theorem conjugate_mode (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

theorem real_kernel (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (x : ℝ) (p : Pair) : (Gaussian.link a x p : ℂ) = kernel a x p := by
  subst a
  refine physicalHeatSmoothedKernel_real_of_conjugation (eighth x) _ ?_ p.1 p.2
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_mode,residual,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    conjugate_mode,map_mul,Complex.conj_ofReal]
  simp only [residualSymbol,matrixHeat,matrixSymbol,matrixForm,periodicFrequency,frequency,
    gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,neg_neg,neg_sq]

def wick (x : ℝ) (s u : UnitTorus) := torusHeatKernel 1 (radiusTime x/16) (s,u)

theorem wick_cont (x : ℝ) : Continuous (uncurry (wick x)) :=
  (physicalHeatKernelContinuous _ (peeling x)).continuous

theorem wick_swap (x : ℝ) (p q : UnitTorus) : wick x p q = wick x q p := by
  simp only [wick,torusHeatKernel]
  rw [← compactTorusHeat4_even 1 _ (p-q),neg_sub]

theorem wick_real (x : ℝ) (p q : UnitTorus) : conj (wick x p q) = wick x p q :=
  Complex.conj_ofReal _

theorem split_kernel (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (x : ℝ) {f g : UnitTorus → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ p : Pair, f p.1 * joiner a x (p.1-p.2) * g p.2) =
      ∫ p : Pair, (∫ u, wick x p.1 u * f u) * kernel a x p * (∫ u, wick x p.2 u * g u) := by
  let L (p q : Pair) := f p.1 * (Source.integrand (fog x) (Gaussian.link a x) p q : ℂ) * g p.2
  have hc : Continuous (uncurry L) := by unfold L uncurry Source.integrand; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure Pair).prod volume)
    (HasCompactSupport.of_compactSpace _)
  have he (p : Pair) : f p.1 * joiner a x (p.1-p.2) * g p.2 = ∫ q, L p q := by
    rw [joiner_diff]
    simp only [L,integral_mul_const,integral_const_mul,integral_complex_ofReal]
    rfl
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with q
  rw [mul_right_comm _ (kernel a x q),← integral_prod_mul
    (fun u => wick x q.1 u * f u) (fun u => wick x q.2 u * g u),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  have he (s t : UnitTorus) : (fog x (s,t):ℂ) = wick x s t := rfl
  simp only [L,Source.integrand,Complex.ofReal_mul,he,real_kernel hG ha]
  rw [wick_swap x p.1 q.1]
  ring

theorem half_inner (x : ℝ) (p : UnitTorus) (v : UnitTorusL2) :
    (∫ u, wick x p u * ⟪halfWave x u,v⟫_ℂ) = ⟪H x p,v⟫_ℂ := by
  rw [← halfWave_add,torusFourierHeat_inner_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector (peeling x) p,
    physicalHeat_apply_eventuallyEq_inner (peeling x) v] with u hu hv
  rw [halfWave,halfWave,hv,hu,RCLike.inner_apply]
  change wick x p u * _ = _ * conj (wick x p u)
  rw [wick_real,mul_comm]

theorem half_inner_left (x : ℝ) (p : UnitTorus) (v : UnitTorusL2) :
    (∫ u, wick x p u * ⟪v,halfWave x u⟫_ℂ) = ⟪v,H x p⟫_ℂ := by
  rw [← inner_conj_symm,← half_inner,← integral_conj]
  simp only [map_mul,wick_real,inner_conj_symm]

theorem half_resolve (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (x : ℝ) (u v : UnitTorusL2) :
    (∫ p : Pair, ⟪u,halfWave x p.1⟫_ℂ * joiner a x (p.1-p.2) * ⟪halfWave x p.2,v⟫_ℂ) =
      ⟪u,connector a x v⟫_ℂ := by
  have hc : Continuous (halfWave x) := continuous_physicalHeatVector _
  rw [split_kernel hG ha x (continuous_const.inner hc) (hc.inner continuous_const)]
  simp_rw [half_inner_left,half_inner]
  exact resolve _ _ _ _

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
