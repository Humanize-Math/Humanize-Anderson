import Critical.AlarmTransportKernel
import Critical.StayMaximum

/-! The anisotropic propagated slot has physical mass at most six
times the source time. This uses the positive heat average and duality
on the torus, so the bound is uniform in the target smoothing time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Modes Stay.Source
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 920000


theorem diagonal_cost (y : ℝ) : volumeCost (diagonal y) = 1 := by
  have ht : 0 < radiusTime y/4 := by have := pos y; positivity
  calc
    _ = ∫ x : UnitTorus, compactTorusHeat4 1 (radiusTime y/4) (0-x) := by
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector ht (0:UnitTorus)] with x hx
      rw [diagonal,hx,torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg]
      exact periodHeat4Real_nonneg _ _ _
    _ = _ := (integral_sub_left_eq_self (compactTorusHeat4 1 (radiusTime y/4))
      volume 0).trans (compactTorusHeat4_mass 1 ht)

private def unitTime : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsProbabilityMeasure unitTime := by
  constructor
  simp [unitTime,Real.volume_Ioc]

private theorem scalar_average {T r : ℝ} (ht : 0 < T) (hl : 0 < r) :
    (∫ t, freeHeatSymbol (max 0 (t*T)) r ∂unitTime) = cutoffGreenSymbol T r / T := by
  have he : (fun t => freeHeatSymbol (max 0 (t*T)) r) =ᵐ[unitTime]
      (fun t => Real.exp (t * -(T*r))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht'
    rw [max_eq_right (mul_nonneg ht'.1.le ht.le),freeHeatSymbol]
    congr 1
    ring
  rw [integral_congr_ae he,unitTime,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr (mul_pos ht hl).ne'),
    integral_exp,smul_eq_mul,one_mul,zero_mul,Real.exp_zero,cutoffGreenSymbol,freeHeatSymbol,neg_mul]
  field_simp
  ring
 
theorem green_average_bound (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) {T : ℝ} (ht : 0 < T)
    {f : UnitTorusL2} (hf : f ∈ supBall 1) :
    ∃ u ∈ supBall 1, green a T f = (T:ℂ) • u := by
  let F (t : ℝ) := heatAt G hG (t*T) f
  have hm : Measurable F := (heatAt_measurable G hG f).comp (measurable_id.mul_const T)
  have hf' : ∀ᵐ t ∂unitTime, F t ∈ supBall 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t hs
    exact heat_maximum G hG _ (mul_nonneg hs.1.le ht.le) f zero_le_one hf
  have hi := supBall_integrable zero_le_one hm hf'
  let u := ∫ t, F t ∂unitTime
  refine ⟨u,(supBall_convex 1).integral_mem (supBall_closed 1) hf' hi,?_⟩
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hv : (torusOperatorFourierBasis 1).repr u k =
      ((cutoffGreenSymbol T (matrixSymbol G k) / T : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr f k := by
    rw [show (torusOperatorFourierBasis 1).repr u k =
      ∫ t, (torusOperatorFourierBasis 1).repr (F t) k ∂unitTime by
        simp only [HilbertBasis.repr_apply_apply,u,integral_inner hi]]
    simp_rw [F,heatAt,torusFourierMultiplier_repr]
    rw [integral_mul_const,integral_complex_ofReal,
      scalar_average (r := matrixSymbol G k) ht ((matrixHeat G hG).pos k)]
  rw [green_repr a ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hv,
    ← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ ht.ne',ha]

theorem green_cost (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) {T : ℝ} (ht : 0 < T)
    (u : UnitTorusL2) : volumeCost (green a T u) ≤ T * volumeCost u := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase (green a T u)
  obtain ⟨v,hv,hv'⟩ := green_average_bound a hG ha ht (f := w) hw
  rw [← he]
  refine (Complex.re_le_norm _).trans ?_
  have h : ⟪w,green a T u⟫_ℂ = ⟪green a T w,u⟫_ℂ := (a.sym_short _ _ _).symm
  rw [h,hv',inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (volumeCost_pair hv _) ht.le

theorem slot_cost (a : RealAxis.HeatSymbol) {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.ω = matrixSymbol G) (x y : ℝ) : volumeCost (slot a x y) ≤ 6*radiusTime x := by
  have hp : 0 < 2*link a x 0 := mul_pos zero_lt_two (cutoffGreenSymbol_pos (pos _) (a.pos _))
  have hl : link a x 0 ≤ radiusTime x := cutoffGreenSymbol_le_time (a.pos _)
  have hg := green_cost a hG ha (pos x) (diagonal y)
  rw [diagonal_cost,mul_one] at hg
  refine (volumeCost_add_le _ _).trans ?_
  rw [volumeCost_smul,volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    diagonal_cost,show ‖(4:ℂ)‖ = 4 by norm_num]
  linarith only [hg,hl]

end Critical.Shield.Alarm.Mass
