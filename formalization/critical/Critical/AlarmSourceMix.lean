import Critical.AlarmColumnFubini

/-! Fubini for the mixed derivative terms of spatial moments. The two
smoothed fields may differ, and the weight may be random. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

def crossC (u v : UnitTorusL2) : C(UnitTorus,ℂ) :=
  ⟨fun x => ⟪torusTranslationIsometry x u,v⟫_ℂ,
    (continuous_unitTorusTranslation u).inner continuous_const⟩

theorem crossC_norm (u v : UnitTorusL2) : ‖crossC u v‖ ≤ ‖u‖*‖v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact (norm_inner_le_norm (𝕜 := ℂ) (torusTranslationIsometry x u) v).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

theorem crossC_cont : Continuous (Function.uncurry crossC) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let d (q : UnitTorusL2 × UnitTorusL2) := ‖q.1‖*‖q.2-p.2‖ + ‖q.1-p.1‖*‖p.2‖
  have ht : Tendsto d (𝓝 p) (𝓝 0) := by
    simpa [d] using (show Continuous d by unfold d; fun_prop).tendsto p
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) ht
  apply (ContinuousMap.norm_le _ (show 0 ≤ d q by unfold d; positivity)).mpr
  intro x
  let T := torusTranslationIsometry x
  have he : (Function.uncurry crossC q - Function.uncurry crossC p) x =
      ⟪T q.1,q.2-p.2⟫_ℂ + ⟪T (q.1-p.1),p.2⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,ContinuousMap.sub_apply]
    change ⟪T q.1,q.2⟫_ℂ - ⟪T p.1,p.2⟫_ℂ = _
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem crossC_L2 (u v : UnitTorusL2) :
    ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ (crossC u v) = correlation u v := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (crossC u v)).trans (correlation_ae u v).symm

theorem crossC_eq (u v : UnitTorusL2) {F G : UnitTorus → ℂ}
    (hu : ⇑u =ᵐ[(volume : Measure UnitTorus)] F) (hv : ⇑v =ᵐ[(volume : Measure UnitTorus)] G)
    (x : UnitTorus) : crossC u v x = ∫ y, G y * conj (F (y-x)) := by
  change ⟪torusTranslationIsometry x u,v⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hm : MeasurePreserving (fun z : UnitTorus => z-x) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-x))
  filter_upwards [hv,torusTranslationIsometry_coe x u,hm.quasiMeasurePreserving.ae hu]
    with y hy ht h
  rw [ht,hy,h,RCLike.inner_apply]

structure RelativeTerm (μ : Measure Z) (u : Z → UnitTorusL2)
    (F : Z → UnitTorus → UnitTorus → ℂ) where
  c : Z → C(UnitTorus,ℂ)
  int : Integrable c μ
  rep : ∀ z, ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ (c z) = u z
  test : ∀ z p, c z p = ∫ q, F z q (q-p)
  each : ∀ z p, Integrable (fun q => F z q (q-p)) volume
  joint : ∀ p, Integrable (fun z : Z × UnitTorus => F z.1 z.2 (z.2-p)) (μ.prod volume)

namespace RelativeTerm
variable {u v : Z → UnitTorusL2} {F G : Z → UnitTorus → UnitTorus → ℂ}

def add (a : RelativeTerm μ u F) (b : RelativeTerm μ v G) :
    RelativeTerm μ (fun z => u z + v z) (fun z p q => F z p q + G z p q) where
  c z := a.c z + b.c z
  int := a.int.add b.int
  rep z := by rw [map_add,a.rep,b.rep]
  test z p := by
    rw [ContinuousMap.add_apply,a.test,b.test,integral_add (a.each z p) (b.each z p)]
  each z p := (a.each z p).add (b.each z p)
  joint p := (a.joint p).add (b.joint p)

theorem averaged (a : RelativeTerm μ u F) :
    ⇑(∫ z, u z ∂μ) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, ∫ z, F z q (q-p) ∂μ := by
  let T := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ (E := ℂ)
  have he : T (∫ z, a.c z ∂μ) = ∫ z, u z ∂μ := by
    rw [← T.integral_comp_comm a.int]
    simp only [T,a.rep]
  rw [← he]
  refine (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (∫ z, a.c z ∂μ)).trans (.of_forall fun p => ?_)
  have h : (∫ z, a.c z ∂μ) p = ∫ z, a.c z p ∂μ :=
    ((ContinuousMap.evalCLM ℂ p).integral_comp_comm a.int).symm
  rw [h]
  simp_rw [a.test]
  exact integral_integral_swap (a.joint p)

theorem avg_int (a : RelativeTerm μ u F) (p : UnitTorus) :
    Integrable (fun q => ∫ z, F z q (q-p) ∂μ) volume :=
  (a.joint p).integral_prod_right

end RelativeTerm
end Critical.Shield.Alarm.Mass
