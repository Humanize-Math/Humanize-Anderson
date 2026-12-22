import Critical.AlarmFluxMixTransfer

/-! Second moments of the two physical slots produced by a single
connector. The common constant is independent of the heat radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B D c w H : ℝ} {M : Test} {F G : Z → Test}

def Second (ν : Measure Z) (F : Z → Test) (w A : ℝ) :=
  ∀ x y, (∫ z, |envelopeAt F id w x y z|^2 ∂ν) ≤ A^2

theorem Fourth.second (h : Fourth μ F w A) (hF : Measurable (joint F))
    (hf : ∀ z p, |F z p| ≤ H) (hw : 0 < w) (ha : 0 < A) :
    Second μ F w A := by
  intro x y
  let X := envelopeAt F id w x y
  have hm : Measurable X :=
    (measurable_physicalKernelScaleEnvelope hw _ hF).comp (measurable_const.prodMk measurable_id)
  have he (z) : |X z| ≤ (w^6*(1+dist x y/w)^16)*H := by
    change |w^6*(1+dist x y/w)^16*F z (x,y)| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w^6*(1+dist x y/w)^16)]
    exact mul_le_mul_of_nonneg_left (hf z _) (by positivity)
  have hg := four_product he (fun _ : Z => abs_one.le) hm measurable_const ha zero_lt_one
    (h x y) (by simp)
  simpa only [X,mul_one] using hg

theorem mixed_int_bound (hF : Measurable (joint F)) (hG : Measurable (joint G))
    (hf : ∀ z p, |F z p| ≤ H) (hg : ∀ z p, |G z p| ≤ H) (M : Test)
    (x y : UnitTorus) (r : ℝ) :
    Integrable (fun z => |r*mixed (F z) M (G z) (x,y)|^2) μ := by
  have ht : Measurable (fun a : Z × space => F a.1 (x,a.2.1)*M a.2*G a.1 (a.2.2,y)) :=
    ((hF.comp ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      measurable_fst)).mul (M.continuous.measurable.comp measurable_snd)).mul
      (hG.comp (((measurable_snd.comp measurable_snd).prodMk measurable_const).prodMk measurable_fst))
  have hm : Measurable (fun z => mixed (F z) M (G z) (x,y)) :=
    ht.stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const ((|r| *(H*‖M‖*H))^2)).mono'
    (((hm.const_mul r).abs.pow_const _).aestronglyMeasurable) (.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (sq_nonneg _),abs_mul]
  have hh := (abs_nonneg _).trans (hf z (x,y))
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (H*‖M‖*H)) (.of_forall ?_)).trans_eq
    (by rw [integral_const,measureReal_univ_eq_one,one_smul])
  intro u
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (hf _ _) (by simpa using M.norm_coe_le_norm u)
    (abs_nonneg _) hh) (hg _ _) (abs_nonneg _) (by positivity)

theorem second_transfer (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {w A B H : ℝ}, 0 < w → 0 < A → 0 < B →
    ∀ {M : Test}, Link M w D c →
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F G : Z → Test},
    Measurable (joint F) → Measurable (joint G) → (∀ z p, |F z p| ≤ H) → (∀ z p, |G z p| ≤ H) →
    Fourth μ F w A → Fourth μ G w B →
      Second μ (fun z => Source.triple M (F z)) w (T*(A*A)) ∧
      Second μ (fun z => mixedSlot M (F z) (G z)) w (2*T*(A*B)) := by
  obtain ⟨T,hT,ht⟩ := mixed_transfer hc hd
  refine ⟨T,hT,?_⟩
  intro w A B H hw ha hb M hm Z _ μ _ F G hF hG hf hg h₁ h₂
  constructor
  · intro x y
    exact ht hw ha ha hm hF hF hf hf h₁ h₁ x y
  intro x y
  let r := w^6*(1+dist x y/w)^16
  have h₃ := mixed_int_bound (μ := μ) hF hG hf hg M x y r
  have h₄ := mixed_int_bound (μ := μ) hG hF hg hf M x y r
  have h₅ := ht hw ha hb hm hF hG hf hg h₁ h₂ x y
  have h₆ := ht hw hb ha hm hG hF hg hf h₂ h₁ x y
  let Y (z) := envelopeAt (fun z => mixedSlot M (F z) (G z)) id w x y z
  have hy : Measurable Y :=
    (measurable_physicalKernelScaleEnvelope hw _ (cross_measurable hF hG M)).comp
      (measurable_const.prodMk measurable_id)
  have hu (z) : |Y z|^2 ≤
      2*(|r*mixed (F z) M (G z) (x,y)|^2+|r*mixed (G z) M (F z) (x,y)|^2) := by
    change |r * mixedSlot M (F z) (G z) (x,y)|^2 ≤ _
    rw [mixedSlot,cross_formula,mul_add,sq_abs,sq_abs,sq_abs]
    linarith only [sq_nonneg (r*mixed (F z) M (G z) (x,y)-r*mixed (G z) M (F z) (x,y))]
  have hi := (h₃.add h₄).const_mul 2
  have hi' : Integrable (fun z => |Y z|^2) μ :=
    hi.mono' (hy.abs.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu z)
  refine (integral_mono hi' hi hu).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add h₃ h₄]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₅ h₆) zero_le_two).trans_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
