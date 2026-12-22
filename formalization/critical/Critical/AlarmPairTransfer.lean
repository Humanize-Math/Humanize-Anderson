import Critical.AlarmPairOriginal
import Critical.AlarmPairMoment

/-! Linear decay for a stationary centered residual. No reflection
invariance of the mollifier or the masks is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairTransferProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x y t κ : ℝ}
local notation "Y" => Ends (Fin 2)

theorem sent_contract (ht : 0 < t) {F : Y → ℂ} (h : Continuous F) :
    (∫ x, ‖sent t F x‖) ≤ ∫ y, ‖F y‖ := by
  letI : BorelSpace Y := ends_borel
  have hc : Continuous (fun z : Y × Y => channel t z.1 z.2 * F z.2) :=
    (channel_cont ht).mul (h.comp continuous_snd)
  have he (y : Y) : (∫ x, ‖channel t x y * F y‖) = ‖F y‖ := by
    let f (i : Fin 2 × Bool) (x : UnitTorus) := ‖torusHeatKernel 1 t (x,y i)‖
    simp only [channel,norm_mul,norm_prod,integral_mul_const]
    rw [integral_fintype_prod_eq_prod _ f]
    simp only [f,leg_mass ht,Finset.prod_const_one,one_mul]
  have hi := hc.norm.integrable_of_hasCompactSupport
    (μ := (volume : Measure Y).prod volume) (HasCompactSupport.of_compactSpace _)
  have hu : (∫ x, ∫ y, ‖channel t x y * F y‖) = ∫ y, ‖F y‖ := by
    rw [integral_integral_swap hi]
    simp only [he]
  rw [← hu]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall fun _ => norm_integral_le_integral_norm _)

theorem decay (hk : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y W : ℝ},
      Inputs V D a x → x ≤ y → Real.exp y ≤ 1 →
      Price κ (Real.exp x) W (cleared μ V x) →
      (∫ z, ‖cleared μ V y z‖) ≤ B * Real.exp (x-y) * W := by
  obtain ⟨C,hC,hc⟩ := collapse_bound hk
  let B := 2+2*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro Z _ μ _ V D a x y W h hxy hy p
  have ht := ordinary p hk (Real.exp_pos _)
  have hW := (integral_nonneg (fun _ => norm_nonneg _)).trans ht
  have hmon : (∫ z, ‖cleared μ V y z‖) ≤ W := by
    obtain hlt | rfl := hxy.lt_or_eq
    · have hpos := sub_pos.mpr (peeled_mono hlt)
      have he := residual_sent μ (limited h) (charge μ V) hpos (sub_add_cancel _ _)
      unfold cleared
      rw [← he]
      exact (sent_contract hpos p.cont).trans ht
    · exact ht
  rw [Real.exp_sub]
  by_cases hu : Real.exp y ≤ 2*Real.exp x
  · have hb : 1 ≤ B*(Real.exp x/Real.exp y) := by
      rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),one_mul]
      exact hu.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) (Real.exp_pos _).le)
    exact hmon.trans (le_mul_of_one_le_left hW hb)
  let r := Real.sqrt ((Real.exp y)^2-(Real.exp x)^2)
  have he := Real.exp_pos x
  have hr : r^2 = (Real.exp y)^2-(Real.exp x)^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ he.le (Real.exp_le_exp.mpr hxy) _))
  have hl : Real.exp y ≤ 2*r := by
    have hu' := not_le.mp hu
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    rw [mul_pow,hr]
    linarith only [pow_le_pow_left₀ (by positivity) hu'.le 2,sq_nonneg (Real.exp y)]
  have hp : 0 < r := by linarith only [hl,Real.exp_pos y]
  have hr' : r ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hr]
    exact (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le hy _)
  have hd : 1/16*r^2 + radiusTime x/16 = radiusTime y/16 := by
    unfold radiusTime
    rw [hr]
    ring
  unfold cleared
  rw [← residual_sent μ (limited h) (charge μ V) (by positivity) hd]
  refine (hc he hp hr' p (cleared_zero μ h)).trans (mul_le_mul_of_nonneg_right ?_ hW)
  have hx : Real.exp x/r ≤ 2*(Real.exp x/Real.exp y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hl he.le]
  refine (mul_le_mul_of_nonneg_left hx hC).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (by positivity)

end Critical.Shield.Alarm.Mass.Force.PairHeat
