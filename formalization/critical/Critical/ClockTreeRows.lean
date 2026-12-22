import Critical.ClockTwistError
import Critical.ShortCubicSend

/-! Testing a six-leaf heat channel returns characters at the two branch points. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple

theorem row_heat_exact (x : ℝ) (k : Grid 4) (y : UnitTorus) :
    (∫ z, Pin.row x k z * torusHeatKernel 1 (radiusTime x/16) (z,y)) =
      torusOperatorModeFn 1 k y := by
  have hr : Continuous (Pin.row x k) := continuous_const.mul (continuous_unitTorusOperatorModeFn k)
  have hc : Continuous (fun p : UnitTorus × UnitTorus =>
      Pin.row x k p.2 * torusHeatKernel 1 (radiusTime x/16) (p.2,p.1)) :=
    (hr.comp continuous_snd).mul ((physicalHeatKernelContinuous _ (peeling x)).continuous.comp
      (continuous_snd.prodMk continuous_fst))
  refine congrFun (Measure.eq_of_ae_eq (Pin.row_heat x k) ?_ (continuous_unitTorusOperatorModeFn k)) y
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure UnitTorus)) hc isCompact_univ

theorem row_conj_heat_exact (x : ℝ) (k : Grid 4) (y : UnitTorus) :
    (∫ z, conj (Pin.row x k z) * torusHeatKernel 1 (radiusTime x/16) (z,y)) =
      conj (torusOperatorModeFn 1 k y) := by
  rw [← row_heat_exact x k y,← integral_conj]
  simp only [map_mul,torusHeatKernel,Complex.conj_ofReal]

abbrev Legs := Fin 3 → Frequencies

def tipMode (k : Legs) (u : Vertices) : ℂ :=
  ∏ i : Fin 3, conj (torusOperatorModeFn 1 (k i).1 (u (i,false))) *
    torusOperatorModeFn 1 (k i).2 (u (i,true))

theorem channel_mode (x : ℝ) (k : Legs) (p : Vertices) :
    (∫ z, test x k z * channel (radiusTime x/16) z p) = tipMode k p := by
  let f (i : Fin 3 × Bool) (z : UnitTorus) :=
    if i.2 then Pin.row x (k i.1).2 z else conj (Pin.row x (k i.1).1 z)
  have he (z : Vertices) : test x k z = ∏ i, f i (z i) := by
    rw [test,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    simp only [f,Pin.row,read,Bool.false_eq_true,if_false,if_true,map_mul,map_inv₀,mul_inv]
    ring
  let F (i : Fin 3 × Bool) (z : UnitTorus) := f i z * torusHeatKernel 1 (radiusTime x/16) (z,p i)
  simp only [he,channel,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ F]
  simp only [F,f,tipMode,Fintype.prod_prod_type,Fintype.prod_bool,if_true,Bool.false_eq_true,if_false,
    row_heat_exact,row_conj_heat_exact]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

theorem sum_mode (x : ℝ) (k : Legs) (s : Pair) :
    (∫ u, test x k u * sumPattern x u s) =
      six (fun q i _ => tipMode k (coloring s q i)) := by
  letI : BorelSpace Vertices := ends_borel
  let F (q i _ : Fin 3) (u : Vertices) := test x k u * channel (radiusTime x/16) u (coloring s q i)
  have hc (q i j : Fin 3) : Integrable (F q i j) volume := by
    have hu : Continuous (fun u : Vertices => (u,coloring s q i)) :=
      continuous_id.prodMk continuous_const
    exact ((test_cont x k).mul ((channel_cont (peeling x)).comp hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h (u) : test x k u * sumPattern x u s = six (fun q i j => F q i j u) := by
    simp only [color_eq,F,six,mul_add]
  simp_rw [h]
  rw [six_integral F hc]
  simp only [F,channel_mode]

end Triple
end Critical.TwoLoop.Physical.Character

