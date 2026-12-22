import Critical.AlarmForceLocal
import FixedMass.PhysicalHeatCumulantMass

/-! Half-time testing of the actual random operator kernels. Free
endpoints are integrated against one and fixed endpoints against heat. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 620000

abbrev Foot := Option UnitTorus

def leg (t : ℝ) (i : Foot) (u : UnitTorus) : ℂ :=
  i.elim 1 (fun p => torusHeatKernel 1 t (p,u))

def wave {t : ℝ} (ht : 0 < t) (i : Foot) : UnitTorusL2 :=
  i.elim unitVector (physicalHeatVector ht)

def test (t : ℝ) (i j : Foot) (z : Pair) := leg t i z.1 * leg t j z.2

variable {t s : ℝ}

theorem leg_cont (ht : 0 < t) (i : Foot) : Continuous (leg t i) := by
  cases i with
  | none => exact continuous_const
  | some p => exact ((physicalHeatKernelContinuous t ht).curry p).continuous

theorem leg_real (t : ℝ) (i : Foot) (y : UnitTorus) :
    conj (leg t i y) = leg t i y := by
  cases i <;> simp [leg,torusHeatKernel]

theorem test_cont (ht : 0 < t) (i j : Foot) : Continuous (test t i j) :=
  ((leg_cont ht i).comp continuous_fst).mul ((leg_cont ht j).comp continuous_snd)

theorem wave_ae (ht : 0 < t) (i : Foot) :
    ⇑(wave ht i) =ᵐ[(volume : Measure UnitTorus)] leg t i := by
  cases i with
  | none => exact unit_ae
  | some p => exact eventuallyEq_physicalHeatVector ht p

theorem wave_add (hs : 0 < s) (ht : 0 < t) (i : Foot) :
    torusFourierHeat s hs.le (wave ht i) = wave (add_pos hs ht) i := by
  cases i with
  | none => exact torusFourierHeat_apply_unit_zeroMode hs
  | some p => exact physicalHeatVector_add hs ht p

theorem tested (hs : 0 < s) (ht : 0 < t) (i j : Foot) (V : UnitTorusOperator) :
    (∫ z, test t i j z * physicalHeatSmoothedKernel hs V z) =
      ⟪wave (add_pos hs ht) i,V (wave (add_pos hs ht) j)⟫_ℂ := by
  have hc := (test_cont ht i j).mul (continuous_physicalHeatSmoothedKernel hs V)
  refine (integral_prod (μ := (volume : Measure UnitTorus)) (ν := volume) _
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans ?_
  rw [← wave_add hs ht i,← wave_add hs ht j,torusFourierHeat_inner_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_ae ht i,physicalHeat_apply_eventuallyEq_inner hs
    (V (torusFourierHeat s hs.le (wave ht j)))] with p hi he
  rw [hi,he,RCLike.inner_apply]
  change _ = _ * conj (leg t i p)
  rw [leg_real,← physicalHeatSmoothedKernel_integral_apply,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [wave_ae ht j] with q hj
  rw [hj,test]
  ring

theorem peeling (x : ℝ) : 0 < radiusTime x/16 := by have := pos x; positivity

theorem wave_double (x : ℝ) (i : Foot) :
    wave (add_pos (peeling x) (peeling x)) i = wave (eighth x) i := by
  have he : radiusTime x/16 + radiusTime x/16 = radiusTime x/8 := by ring
  have hw {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) : wave hs i = wave ht i := by
    subst t
    rfl
  exact hw _ _ he

theorem tested_double (x : ℝ) (i j : Foot) (V : UnitTorusOperator) :
    (∫ z, test (radiusTime x/16) i j z * physicalHeatSmoothedKernel (peeling x) V z) =
      ⟪wave (eighth x) i,V (wave (eighth x) j)⟫_ℂ := by
  rw [tested (peeling x) (peeling x),wave_double,wave_double]

end Critical.Shield.Alarm.Mass.Force
