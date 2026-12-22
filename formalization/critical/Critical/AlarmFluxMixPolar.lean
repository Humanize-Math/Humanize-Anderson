import Critical.AlarmFluxMixTape

/-! Polarizing the relative kernel at the physical heat time.
The sign is carried by the unmarked column. Consequently the
initial comparison only pays the small ordinary noise. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}

theorem SymField.smul (h : SymField V) (s : ℝ) : SymField (s • V) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨?_,⟨‖s‖*B,by positivity,?_⟩,?_⟩
  · simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply]
    exact (measurable_const (a := s)).smul h.meas
  · intro z
    rw [Pi.smul_apply,← Complex.coe_smul s (V z),norm_smul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  intro z u w
  rw [Pi.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul s (V z u),← Complex.coe_smul s (V z w),inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,h.sym]

theorem SymField.twisted (h : SymField V) (g : SymField U) (x s : ℝ) :
    SymField (twist V U x s) :=
  (h.smul _).add (g.smul _)

theorem SymField.observed (h : SymField V) : Observable V :=
  ⟨h.meas,⟨_,h.bound.choose_spec.2⟩,fun z => h.sym z _ _⟩

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem SymField.auto_int (h : SymField V) (x : ℝ) :
    Integrable (fun z => auto (smoothColumn μ V x z)) μ := by
  obtain ⟨B,hb⟩ := h.observed.column_bound μ
  have hm : Measurable (smoothColumn μ V x) :=
    (torusFourierHeat _ _).measurable.comp (h.observed.column_meas μ)
  refine (integrable_const (B^2)).mono' (measurable_auto.comp hm).aestronglyMeasurable ?_
  refine .of_forall fun z => (auto_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  exact ((torusFourierHeat _ _).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans (hb z))

theorem center_add (h : SymField V) (g : SymField U) (z : Z) :
    centeredColumn μ (V+U) z = centeredColumn μ V z + centeredColumn μ U z := by
  have hs : Kernel.constant (V+U) = fun z => Kernel.constant V z + Kernel.constant U z := by
    funext z
    simp only [Kernel.constant,Pi.add_apply,ContinuousLinearMap.add_apply,
      inner_add_right,Complex.add_re]
  simp only [centeredColumn,hs,integral_add (h.constant μ) (g.constant μ),
    Pi.add_apply,ContinuousLinearMap.add_apply,Complex.ofReal_add,add_smul]
  abel

omit [IsProbabilityMeasure μ] in
theorem center_scale (V : Z → UnitTorusOperator) (z : Z) (c : ℝ) :
    centeredColumn μ (c • V) z = c • centeredColumn μ V z := by
  have hs : Kernel.constant (c • V) = fun z => c * Kernel.constant V z := by
    funext z
    unfold Kernel.constant
    rw [Pi.smul_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul c (V z unitVector),
      inner_smul_right,Complex.re_ofReal_mul]
  unfold centeredColumn
  rw [hs,integral_const_mul]
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,
    Complex.ofReal_mul,mul_smul,smul_sub,← Complex.coe_smul]

theorem smooth_add (h : SymField V) (g : SymField U) (x : ℝ) (z : Z) :
    smoothColumn μ (V+U) x z = smoothColumn μ V x z + smoothColumn μ U x z := by
  change torusFourierHeat _ _ (centeredColumn μ (V+U) z) = _
  rw [center_add μ h g,map_add]
  rfl

theorem smooth_twist (h : SymField V) (g : SymField U) (x s : ℝ) (z : Z) :
    smoothColumn μ (twist V U x s) x z =
      s • smoothColumn μ V x z + (radiusTime x)⁻¹ • smoothColumn μ U x z := by
  unfold twist
  rw [smooth_add μ (h.smul s) (g.smul _)]
  have he (T : Z → UnitTorusOperator) (c : ℝ) :
      smoothColumn μ (c • T) x z = c • smoothColumn μ T x z := by
    change torusFourierHeat _ _ (centeredColumn μ _ z) = _
    rw [center_scale,← Complex.coe_smul,map_smul,← Complex.coe_smul]
    rfl
  rw [he,he]

private theorem auto_identity (u v : UnitTorusL2) {t : ℝ} (ht : 0 < t) :
    auto (u+v) - auto u - auto v =
      (t/2) • (auto ((1:ℝ) • u + t⁻¹ • v) - auto ((-1:ℝ) • u + t⁻¹ • v)) := by
  have ha (v : UnitTorusL2) : auto v = Mass.cross v v := rfl
  have he : auto ((1:ℝ) • u + t⁻¹ • v) - auto ((-1:ℝ) • u + t⁻¹ • v) =
      (2*t⁻¹) • (auto (u+v) - auto u - auto v) := by
    simp only [ha,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    module
  rw [he,smul_smul,show t/2*(2*t⁻¹) = 1 by field_simp,one_smul]

theorem cross_polar (h : SymField V) (g : SymField U) (x : ℝ) :
    crossColumn μ V U x =
      (radiusTime x/2) • (covariant μ (twist V U x 1) x - covariant μ (twist V U x (-1)) x) := by
  simp only [crossColumn,covariant,marginal,Complex.ofReal_one,one_smul]
  have hi : Integrable (fun z => auto (smoothColumn μ (V+U) x z) -
      auto (smoothColumn μ V x z)) μ :=
    ((h.add g).auto_int μ x).sub (h.auto_int μ x)
  rw [← integral_sub ((h.add g).auto_int μ x) (h.auto_int μ x),
    ← integral_sub hi (g.auto_int μ x),
    ← integral_sub ((h.twisted g x 1).auto_int μ x) ((h.twisted g x (-1)).auto_int μ x),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smooth_add μ h g,smooth_twist μ h g,smooth_twist μ h g]
  exact auto_identity _ _ (Mass.pos _)

end Critical.Shield.Alarm.OffBall.Source.Mark

