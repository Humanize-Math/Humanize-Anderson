import Critical.AlarmEndCumulant
import Mathlib.MeasureTheory.Integral.Pi

/-! A common point at all endpoints realizes the diagonal pairing. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable {I : Type} [Fintype I] (x : ℝ)

def endpoint (k : I → Node) (i : I × Bool) : Foot :=
  if i.2 then (k i.1).2 else (k i.1).1

def common (z : Ends I) (y : UnitTorus) :=
  ∏ i, torusHeatKernel 1 (radiusTime x/16) (z i, y)

def smear (z : Ends I) := ∫ y, common x z y

theorem testing_ends (k : I → Node) (z : Ends I) :
    testing x k z = ∏ i, leg (radiusTime x/16) (endpoint k i) (z i) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  rfl

theorem common_cont :
    Continuous (fun t : Ends I × UnitTorus => common x t.1 t.2) :=
  continuous_finset_prod _ fun i _ =>
    (physicalHeatKernelContinuous _ (peeling x)).continuous.comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

theorem smear_cont : Continuous (smear (I := I) x) := by
  simpa only [smear,setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure UnitTorus))
      (common_cont (I := I) x) isCompact_univ

theorem leg_twice (i : Foot) (y : UnitTorus) :
    (∫ z, leg (radiusTime x/16) i z * torusHeatKernel 1 (radiusTime x/16) (z,y)) =
      leg (radiusTime x/8) i y := by
  have ht := peeling x
  cases i with
  | none =>
    simp only [leg,Option.elim_none,one_mul,torusHeatKernel]
    rw [integral_complex_ofReal,integral_sub_right_eq_self,compactTorusHeat4_mass _ ht,
      Complex.ofReal_one]
  | some p =>
    have he := congrArg Complex.ofReal (compactTorusHeat4_semigroup 1 ht ht p y)
    rw [← integral_complex_ofReal,show radiusTime x/16 + radiusTime x/16 = radiusTime x/8 by ring] at he
    simpa only [leg,Option.elim_some,torusHeatKernel,Complex.ofReal_mul] using he

def glued (k : I → Node) :=
  ∫ y, ∏ i, test (radiusTime x/8) (k i).1 (k i).2 (y,y)

theorem ends_borel : BorelSpace (Ends I) :=
  Pi.borelSpace (X := fun _ : I × Bool => UnitTorus)

theorem tested_smear (k : I → Node) :
    (∫ z, testing x k z * smear x z) = glued x k := by
  letI : BorelSpace (Ends I) := ends_borel
  have hc := ((testing_cont x k).comp continuous_fst).mul (common_cont (I := I) x)
  simp only [smear,← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  let F (i : I × Bool) (u : UnitTorus) :=
    leg (radiusTime x/16) (endpoint k i) u * torusHeatKernel 1 (radiusTime x/16) (u,y)
  simp only [testing_ends,common,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ F]
  simp only [F,leg_twice,Fintype.prod_prod_type,Fintype.prod_bool]
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

end Critical.Shield.Alarm.Mass.Force
