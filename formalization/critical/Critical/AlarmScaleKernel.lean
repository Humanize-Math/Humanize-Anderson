import Critical.AlarmEndTape
import FixedMass.PhysicalCumulantTransport

/-! The derivative in the half-heat convention has two additional
heat factors on its connector. We integrate those factors into a
modified real kernel, using Fubini only on compact spaces. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleKernelProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable (x : ℝ) (V : UnitTorusOperator)

def fog (x : ℝ) : OffBall.Test :=
  ⟨fun z => (torusHeatKernel 1 (radiusTime x/16) z).re,
    Complex.continuous_re.comp (physicalHeatKernelContinuous _ (peeling x)).continuous⟩

theorem fog_swap (u v : UnitTorus) : fog x (u,v) = fog x (v,u) := by
  simp only [fog,ContinuousMap.coe_mk,torusHeatKernel,Complex.ofReal_re]
  rw [← compactTorusHeat4_even 1 _ (u-v),neg_sub]

def halfWave (x : ℝ) (p : UnitTorus) : UnitTorusL2 := physicalHeatVector (peeling x) p

theorem halfWave_add (p : UnitTorus) :
    torusFourierHeat _ (peeling x).le (halfWave x p) = H x p :=
  (wave_add (peeling x) (peeling x) (some p)).trans (wave_double x (some p))

theorem fog_right (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (p q : UnitTorus) :
    ((∫ y, OffBall.Source.raw (peeling x) V (p,y) * fog x (q,y)) : ℝ) =
      (⟪halfWave x p,V (H x q)⟫_ℂ).re ∧
      (((⟪halfWave x p,V (H x q)⟫_ℂ).re:ℝ) : ℂ) = ⟪halfWave x p,V (H x q)⟫_ℂ := by
  have he : (((∫ y, OffBall.Source.raw (peeling x) V (p,y) * fog x (q,y)) : ℝ) : ℂ) =
      ⟪halfWave x p,V (H x q)⟫_ℂ := by
    rw [← halfWave_add,← integral_complex_ofReal,halfWave,halfWave,
      ← physicalHeatSmoothedKernel_integral_apply]
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector (peeling x) q] with y hy
    rw [Complex.ofReal_mul,hy]
    have h := physicalHeatSmoothedKernel_real_of_conjugation (peeling x) V hr p y
    exact congrArg (· * torusHeatKernel 1 (radiusTime x/16) (q,y)) h
  have ht := congrArg Complex.re he
  rw [Complex.ofReal_re] at ht
  exact ⟨ht,by rw [← ht,he]⟩

theorem triple_rearrange (K M B : OffBall.Test)
    (hs : ∀ p q, K (p,q) = K (q,p)) (hb : ∀ p q, B (p,q) = B (q,p))
    (p q : UnitTorus) :
    OffBall.Source.triple (OffBall.Source.triple M B) K (p,q) =
      ∫ z : OffBall.Source.space, (∫ y, K (p,y)*B (z.1,y))*M z*(∫ y, K (q,y)*B (z.2,y)) ∂OffBall.Source.haar := by
  let F (u z : OffBall.Source.space) := K (p,u.1)*OffBall.Source.integrand B M u z*K (u.2,q)
  have hc : Continuous (uncurry F) := by unfold F uncurry OffBall.Source.integrand; fun_prop
  letI : OpensMeasurableSpace OffBall.Source.space :=
    inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
  letI : SecondCountableTopology OffBall.Source.space :=
    inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
  have hi : Integrable (uncurry F) (OffBall.Source.haar.prod OffBall.Source.haar) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : OffBall.Source.triple (OffBall.Source.triple M B) K (p,q) = ∫ u, ∫ z, F u z ∂OffBall.Source.haar ∂OffBall.Source.haar := by
    change (∫ u, K (p,u.1)*(∫ z, OffBall.Source.integrand B M u z ∂OffBall.Source.haar)*K (u.2,q) ∂OffBall.Source.haar) = _
    simp only [F,integral_mul_const,integral_const_mul]
  rw [hu, integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_right_comm _ (M z),← integral_prod_mul
    (fun y => K (p,y)*B (z.1,y)) (fun y => K (q,y)*B (z.2,y)),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  unfold F OffBall.Source.integrand
  rw [hs u.2 q,hb u.1 z.1]
  ring

end Critical.Shield.Alarm.Mass.Force
