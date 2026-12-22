import Critical.AlarmTransport
import Critical.StayMaximum
import Critical.Effective

noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes Readout Filter ProbabilityTheory Set
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance realGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance realGreenVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance realGreenSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open private unitTime scalar_average from Critical.StaySup
variable {G : KineticMatrix} (hG : matrixCube G (1/8)) {a : RealAxis.HeatSymbol}
    (ha : a.ω = matrixSymbol G) (s : ℝ)
open RealAxis.HeatSymbol

include hG ha in
theorem shortGreen_sup {f : UnitTorusL2} (hf : f ∈ supBall 1) :
    ∃ u ∈ supBall 1, a.shortGreen s f = ((time s:ℝ):ℂ) • u := by
  let T := time s
  have ht : 0 < T := time_pos s
  let F (t : ℝ) := heatAt G hG (t*T) f
  have hm : Measurable F :=
    (heatAt_measurable G hG f).comp (measurable_id.mul_const T)
  have hf' : ∀ᵐ t ∂unitTime, F t ∈ supBall 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht'
    exact heat_maximum G hG _ (mul_nonneg ht'.1.le ht.le) f zero_le_one hf
  have hi := supBall_integrable zero_le_one hm hf'
  let u := ∫ t, F t ∂unitTime
  refine ⟨u,(supBall_convex 1).integral_mem (supBall_closed 1) hf' hi,?_⟩
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [shortGreen,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ha]
  rw [show (torusOperatorFourierBasis 1).repr u k =
    ∫ t, (torusOperatorFourierBasis 1).repr (F t) k ∂unitTime by
      simp only [HilbertBasis.repr_apply_apply,u,integral_inner hi]]
  simp_rw [F,heatAt,torusFourierMultiplier_repr]
  rw [integral_mul_const,integral_complex_ofReal,
    scalar_average (r := matrixSymbol G k) ht ((matrixHeat G hG).pos k)]
  rw [←mul_assoc,←Complex.ofReal_mul]
  change _ = (↑(T*(cutoffGreenSymbol T (matrixSymbol G k)/T):ℝ):ℂ) * _
  rw [mul_div_cancel₀ _ ht.ne']

open Shield.Alarm.Mass
include hG ha in
theorem shortGreen_volume (f : UnitTorusL2) :
    volumeCost (a.shortGreen s f) ≤ time s * volumeCost f := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase (a.shortGreen s f)
  obtain ⟨u,hu,hh⟩ := shortGreen_sup hG ha s hw
  rw [←he]
  refine (Complex.re_le_norm _).trans ?_
  rw [← a.sym_short,hh,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (time_pos s).le]
  exact mul_le_mul_of_nonneg_left (volumeCost_pair hu _) (time_pos s).le

end Critical.Stay.Source
end
