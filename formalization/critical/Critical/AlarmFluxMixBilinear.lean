import Critical.AlarmFluxMixPolar

/-! Exact bilinearity at a fixed smoothing time. In the polarized
derivative only the two crossed sources survive. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {Z : Type} [MeasurableSpace Z] {V U F D : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ]

theorem cross_to_pair (h : SymField V) (g : SymField U) (x : ℝ) :
    crossColumn μ V U x = pairSource μ V U x := by
  simp only [crossColumn,covariant,marginal,Complex.ofReal_one,one_smul]
  have hi : Integrable (fun z => auto (smoothColumn μ (V+U) x z) -
      auto (smoothColumn μ V x z)) μ :=
    ((h.add g).auto_int μ x).sub (h.auto_int μ x)
  rw [← integral_sub ((h.add g).auto_int μ x) (h.auto_int μ x),
    ← integral_sub hi (g.auto_int μ x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [smooth_add μ h g]
  have he (u v : UnitTorusL2) : auto (u+v) - auto u - auto v =
      Mass.cross v u + Mass.cross u v := by
    have ha (t : UnitTorusL2) : auto t = Mass.cross t t := rfl
    simp only [ha,map_add,ContinuousLinearMap.add_apply]
    abel
  exact he _ _

theorem pair_int (h : SymField V) (g : SymField U) (x : ℝ) :
    Integrable (crossed μ V U x) μ := by
  have he (u v : UnitTorusL2) : Mass.cross v u + Mass.cross u v =
      auto (u+v) - auto u - auto v := by
    have ha (t : UnitTorusL2) : auto t = Mass.cross t t := rfl
    simp only [ha,map_add,ContinuousLinearMap.add_apply]
    abel
  refine ((((h.add g).auto_int μ x).sub (h.auto_int μ x)).sub
    (g.auto_int μ x)).congr (.of_forall fun z => ?_)
  simp only [Pi.sub_apply,smooth_add μ h g]
  exact (he _ _).symm

theorem pair_add_right (h : SymField V) (g : SymField U) (f : SymField F) (x : ℝ) :
    pairSource μ V (U+F) x = pairSource μ V U x + pairSource μ V F x := by
  rw [pairSource,pairSource,pairSource,← integral_add (pair_int μ h g x) (pair_int μ h f x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [crossed,crossed,crossed,smooth_add μ g f]
  simp only [← Mass.cross_apply,map_add,ContinuousLinearMap.add_apply]
  abel

omit [IsProbabilityMeasure μ] in
theorem pair_sym (V U : Z → UnitTorusOperator) (x : ℝ) :
    pairSource μ V U x = pairSource μ U V x := by
  apply integral_congr_ae
  filter_upwards with z
  exact add_comm _ _

omit [IsProbabilityMeasure μ] in
theorem pair_smul (V U : Z → UnitTorusOperator) (x c : ℝ) :
    pairSource μ V (c • U) x = c • pairSource μ V U x := by
  have he (z) : smoothColumn μ (c • U) x z = c • smoothColumn μ U x z := by
    change torusFourierHeat _ _ (centeredColumn μ _ z) = _
    rw [center_scale,← Complex.coe_smul,map_smul,← Complex.coe_smul]
    rfl
  rw [pairSource,pairSource,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [crossed,crossed,he]
  simp only [← Mass.cross_apply,map_smul,ContinuousLinearMap.smul_apply,smul_add]

theorem pair_polarized (h : SymField V) (g : SymField U)
    (d : SymField D) (f : SymField F) (x : ℝ) :
    pairSource μ (V+U) (D+F) x - pairSource μ V D x - pairSource μ U F x =
      pairSource μ U D x + pairSource μ V F x := by
  rw [pair_sym μ (V+U),pair_add_right μ (d.add f) h g,pair_sym μ (D+F) V,
    pair_sym μ (D+F) U,pair_add_right μ h d f,pair_add_right μ g d f]
  abel

end Critical.Shield.Alarm.OffBall.Source.Mark

