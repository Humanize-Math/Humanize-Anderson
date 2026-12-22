import Critical.AlarmScaleHeat

/-! The L¹ comparison applies to arbitrary mixtures of marked and
ordinary slots and to the difference across an insertion. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleArrayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleArrayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {I : Type} [Fintype I] {l : ℕ}
    {V U : I → Z → UnitTorusOperator} {μ : Measure Z} [IsFiniteMeasure μ]
    {x y s t : ℝ} {hs : 0 < s} {ht : 0 < t}

structure Limited (V : I → Z → UnitTorusOperator) : Prop where
  meas : ∀ i f, Measurable (fun z => V i z f)
  size : ∃ B, 0 ≤ B ∧ ∀ i z, ‖V i z‖ ≤ B

theorem Limited.cont (h : Limited V) (μ : Measure Z) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Continuous (physicalHeatCumulant μ ht V) := by
  obtain ⟨_,hb,hB⟩ := h.size
  exact continuous_physicalHeatCumulant_of_operator_bound μ ht hb V h.meas hB

theorem Limited.shift (h : Limited V) (μ : Measure Z) [IsFiniteMeasure μ] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (e : (I × Bool) ≃ Fin l) (x : Fin l → UnitTorus) :
    physicalHeatCumulant μ (add_pos hs ht) V (x ∘ e) =
      compactEndpointSmoothing4 1 s (fun y => physicalHeatCumulant μ ht V (y ∘ e)) x := by
  obtain ⟨_,hb,hB⟩ := h.size
  exact physicalHeatCumulant_resmooth_endpoints μ hs ht hb V h.meas hB e x

theorem endpoints (F : Ends I → ℝ) (e : (I × Bool) ≃ Fin l) :
    (∫ z, F z) = ∫ y, F (y ∘ e) := by
  have h := (volume_measurePreserving_piCongrLeft
    (fun _ : I × Bool => UnitTorus) e.symm).integral_comp' F
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg F
  funext i
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I × Bool => UnitTorus) e.symm z (e i)
  simpa only [Equiv.symm_apply_apply,comp_apply] using he

omit [Fintype I] in
theorem continuous_relabel (e : (I × Bool) ≃ Fin l) :
    Continuous (fun z : Fin l → UnitTorus => z ∘ e) :=
  continuous_pi fun i => continuous_apply (e i)

theorem Limited.decrease (h : Limited V) (μ : Measure Z) [IsFiniteMeasure μ] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    (∫ z, ‖physicalHeatCumulant μ (add_pos hs ht) V z‖) ≤
      ∫ z, ‖physicalHeatCumulant μ ht V z‖ := by
  let e := Fintype.equivFin (I × Bool)
  rw [endpoints _ e,endpoints (fun z => ‖physicalHeatCumulant μ ht V z‖) e]
  simp only [h.shift μ hs ht e]
  exact contraction hs ((h.cont μ ht).comp (continuous_relabel e))

theorem Limited.decrease_sub (h : Limited V) (g : Limited U) (μ : Measure Z)
    [IsFiniteMeasure μ] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ z, ‖physicalHeatCumulant μ (add_pos hs ht) V z -
      physicalHeatCumulant μ (add_pos hs ht) U z‖) ≤
      ∫ z, ‖physicalHeatCumulant μ ht V z - physicalHeatCumulant μ ht U z‖ := by
  let e := Fintype.equivFin (I × Bool)
  rw [endpoints _ e,endpoints (fun z => ‖physicalHeatCumulant μ ht V z -
    physicalHeatCumulant μ ht U z‖) e]
  simp only [h.shift μ hs ht e,g.shift μ hs ht e]
  exact contraction_sub hs ((h.cont μ ht).comp (continuous_relabel e))
    ((g.cont μ ht).comp (continuous_relabel e))

theorem peeled_mono (h : x < y) : radiusTime x/16 < radiusTime y/16 :=
  div_lt_div_of_pos_right (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr h) (Real.exp_pos _).le
    (by decide : (2:ℕ) ≠ 0)) (by norm_num)

theorem Limited.compare (h : Limited V) (μ : Measure Z) [IsFiniteMeasure μ] (hx : x ≤ y) :
    (∫ z, ‖physicalHeatCumulant μ (peeling y) V z‖) ≤
      ∫ z, ‖physicalHeatCumulant μ (peeling x) V z‖ := by
  obtain hlt | rfl := hx.lt_or_eq
  · have he {t : ℝ} (ht : 0 < t) (ht' : t = radiusTime y/16) :
        physicalHeatCumulant μ ht V = physicalHeatCumulant μ (peeling y) V := by subst t; rfl
    have hu := h.decrease μ (sub_pos.mpr (peeled_mono hlt)) (peeling x)
    rwa [he _ (sub_add_cancel _ _)] at hu
  · exact le_rfl

theorem Limited.compare_sub (h : Limited V) (g : Limited U) (μ : Measure Z)
    [IsFiniteMeasure μ] (hx : x ≤ y) :
    (∫ z, ‖physicalHeatCumulant μ (peeling y) V z - physicalHeatCumulant μ (peeling y) U z‖) ≤
      ∫ z, ‖physicalHeatCumulant μ (peeling x) V z - physicalHeatCumulant μ (peeling x) U z‖ := by
  obtain hlt | rfl := hx.lt_or_eq
  · have he {t : ℝ} (ht : 0 < t) (ht' : t = radiusTime y/16) (W : I → Z → UnitTorusOperator) :
        physicalHeatCumulant μ ht W = physicalHeatCumulant μ (peeling y) W := by subst t; rfl
    have hu := h.decrease_sub g μ (sub_pos.mpr (peeled_mono hlt)) (peeling x)
    rwa [he _ (sub_add_cancel _ _) V,he _ (sub_add_cancel _ _) U] at hu
  · exact le_rfl

end Critical.Shield.Alarm.Mass.Force
