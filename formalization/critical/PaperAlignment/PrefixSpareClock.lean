import PaperAlignment.PrefixWidth

/-! Join the two unequal heat legs before contracting the kinetic symbol. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance shortLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance shortLegProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable (x : ℝ) (V : UnitTorusOperator)

def spareFog (x : ℝ) : OffBall.Test :=
  ⟨fun z => (torusHeatKernel 1 (spare * radiusTime x) z).re,
    Complex.continuous_re.comp (physicalHeatKernelContinuous _ (spare_time x)).continuous⟩

theorem spareFog_swap (u v : UnitTorus) : spareFog x (u,v) = spareFog x (v,u) := by
  simp only [spareFog,ContinuousMap.coe_mk,torusHeatKernel,Complex.ofReal_re]
  rw [← compactTorusHeat4_even 1 _ (u-v),neg_sub]

def shortWave (x : ℝ) (p : UnitTorus) : UnitTorusL2 := physicalHeatVector (short_time x) p

def spareWave (x : ℝ) (p : UnitTorus) : UnitTorusL2 := physicalHeatVector (spare_time x) p

theorem shortWave_add (p : UnitTorus) :
    torusFourierHeat _ (short_time x).le (spareWave x p) = H x p :=
  (wave_add (short_time x) (spare_time x) (some p)).trans (join_times x (some p))

theorem spareFog_right (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (p q : UnitTorus) :
    ((∫ y, OffBall.Source.raw (short_time x) V (p,y) * spareFog x (q,y)) : ℝ) =
      (⟪shortWave x p,V (H x q)⟫_ℂ).re ∧
      (((⟪shortWave x p,V (H x q)⟫_ℂ).re:ℝ) : ℂ) = ⟪shortWave x p,V (H x q)⟫_ℂ := by
  have he : (((∫ y, OffBall.Source.raw (short_time x) V (p,y) * spareFog x (q,y)) : ℝ) : ℂ) =
      ⟪shortWave x p,V (H x q)⟫_ℂ := by
    rw [← shortWave_add,← integral_complex_ofReal,shortWave,spareWave,
      ← physicalHeatSmoothedKernel_integral_apply]
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector (spare_time x) q] with y hy
    rw [Complex.ofReal_mul,hy]
    have h := physicalHeatSmoothedKernel_real_of_conjugation (short_time x) V hr p y
    exact congrArg (· * torusHeatKernel 1 (spare * radiusTime x) (q,y)) h
  have ht := congrArg Complex.re he
  rw [Complex.ofReal_re] at ht
  exact ⟨ht,by rw [← ht,he]⟩


end Critical.Shield.Alarm.Mass.Force
