import Critical.JointCellWeight

/-! Smoothing one endpoint of a locally bounded random kernel.
The polynomial decay in its two arguments is preserved uniformly. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcMixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 330000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V : Z → UnitTorusOperator}

def Entries (μ : Measure Z) (p : ℕ) {s : ℝ} (hs : 0 < s) (w : ℝ)
    (V : Z → UnitTorusOperator) (A : ℝ) :=
  ∀ x y, Moment μ p (fun z => ‖physicalHeatSmoothedKernel hs (V z) (x,y)‖)
    (weight w x y*(A/w^6))

def mixed (hs : 0 < s) (ht : 0 < t) (V : UnitTorusOperator) (x y : UnitTorus) :=
  ‖⟪V (physicalHeatVector hs x),physicalHeatVector ht y⟫_ℂ‖

theorem mixed_le (hs : 0 < s) (ht : 0 < t) (hst : s < t)
    (V : UnitTorusOperator) (hV : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (x y : UnitTorus) :
    mixed hs ht V x y ≤ ∫ u, ‖torusHeatKernel 1 (t-s) (y,u)‖ *
      ‖physicalHeatSmoothedKernel hs V (x,u)‖ := by
  let T := innerSL ℂ (V (physicalHeatVector hs x))
  have hd := sub_pos.mpr hst
  let f (u : UnitTorus) := torusHeatKernel 1 (t-s) (y,u) • physicalHeatVector hs u
  have hc : Continuous f :=
    (((physicalHeatKernelContinuous (t-s) hd).continuous).comp
      (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector hs)
  have he : (∫ u, f u) = physicalHeatVector ht y := by
    refine (physicalHeatVector_integral_smul hd hs y).trans ?_
    congr 1
    exact sub_add_cancel _ _
  change ‖T (physicalHeatVector ht y)‖ ≤ _
  rw [← he,← T.integral_comp_comm (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  unfold f
  rw [map_smul,norm_smul]
  change _ * ‖⟪V (physicalHeatVector hs x),physicalHeatVector hs u⟫_ℂ‖ = _
  rw [hV]
  rfl

theorem Entries.mixed [IsProbabilityMeasure μ] {hs : 0 < s} (h : Entries μ p hs w V A)
    (hp : 0 < p) (hw : 0 < w) (ha : 0 ≤ A) (_hc : 0 ≤ C) (hD : 0 ≤ D)
    (hm : ∀ f, Measurable (fun z => V z f)) (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hc' : Convolution w C) (ht : 0 < t) (hst : s < t)
    (hd : ∀ x y, ‖torusHeatKernel 1 (t-s) (x,y)‖ ≤ D*w⁻¹^4*weight w x y)
    (x y : UnitTorus) :
    Moment μ p (fun z => Arc.mixed hs ht (V z) x y) (weight w x y*(C*D*A/w^6)) := by
  let ρ (u : UnitTorus) := weight w x u*weight w u y
  let X (z : Z) (u : UnitTorus) := ‖torusHeatKernel 1 (t-s) (y,u)‖ *
    ‖physicalHeatSmoothedKernel hs (V z) (x,u)‖
  have hρ : Continuous ρ := (weight_comp hw (continuous_const (y := x)) continuous_id).mul
    (weight_comp hw continuous_id (continuous_const (y := y)))
  have hρ' (u) : 0 < ρ u := mul_pos (weight_pos hw _ _) (weight_pos hw _ _)
  have hi := hρ.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hT : Measurable (fun u : UnitTorus => ‖torusHeatKernel 1 (t-s) (y,u)‖) :=
    (((physicalHeatKernelContinuous _ (sub_pos.mpr hst)).continuous.comp
      ((continuous_const (y := y)).prodMk continuous_id)).norm.measurable)
  have hM : Measurable (fun z : Z × UnitTorus =>
      ‖physicalHeatSmoothedKernel hs (V z.1) (x,z.2)‖) :=
    ((measurable_physicalHeatKernelField hs V hm).comp
      (((measurable_const (a := x)).prodMk measurable_snd).prodMk measurable_fst)).norm
  have hX : Measurable (uncurry X) := (hT.comp measurable_snd).mul hM
  have hA : 0 ≤ D*w⁻¹^4*(A/w^6) := by positivity
  have hh (u) : Moment μ p (fun z => X z u) (ρ u*(D*w⁻¹^4*(A/w^6))) := by
    have hg : Measurable (fun z => X z u) :=
      (((innerSL ℂ (physicalHeatVector hs x)).measurable.comp
        (hm (physicalHeatVector hs u))).norm).const_mul ‖torusHeatKernel 1 (t-s) (y,u)‖
    have h₀ := weight_pos hw x u
    have h₁ := weight_pos hw u y
    have h₂ : 0 ≤ D*w⁻¹^4*weight w u y := by positivity
    have he := hd y u
    rw [show weight w y u = weight w u y by unfold weight; rw [dist_comm]] at he
    refine ((h x u).dom h₂ hg (fun z => ?_)).mono (by positivity) (le_of_eq ?_)
    · unfold X
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    · unfold ρ
      ring
  have h₀ := Moment.weighted volume hp hA X hX ρ hρ.measurable hi hρ' hh
  have h₁ : 0 ≤ ∫ u, ρ u := integral_nonneg (fun u => (hρ' u).le)
  have hg : Measurable (fun z => Arc.mixed hs ht (V z) x y) :=
    by
      have hc : Continuous (fun u : UnitTorusL2 => ‖⟪u, physicalHeatVector ht y⟫_ℂ‖) :=
        (continuous_id.inner continuous_const).norm
      exact hc.measurable.comp (hm (physicalHeatVector hs x))
  refine (h₀.dom zero_le_one hg (fun z => ?_)).mono (by positivity) ?_
  · rw [one_mul,abs_of_nonneg (show 0 ≤ Arc.mixed hs ht (V z) x y from norm_nonneg _)]
    exact (mixed_le hs ht hst (V z) (hv z) x y).trans (le_abs_self _)
  · rw [one_mul]
    refine (mul_le_mul_of_nonneg_right (hc' x y) hA).trans_eq ?_
    field_simp
    ring


end Critical.Shield.Alarm.OffBall.Source.Arc
