import Critical.AlarmSourceMix

/-! A mixed relative kernel for any two bounded random columns. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 360000

variable {Z : Type} [MeasurableSpace Z] 

variable {V D : Z → UnitTorusOperator}

namespace Observable
variable (h : Observable V) (g : Observable D)

include h in
theorem smooth_bound (μ : Measure Z) (x : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ z, ‖smoothColumn μ V x z‖ ≤ B := by
  obtain ⟨C,hC⟩ := h.column_bound μ
  refine ⟨|C|,abs_nonneg _,fun z => ?_⟩
  exact ((torusFourierHeat _ _).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans
      ((hC z).trans (le_abs_self _)))

include h in
theorem smooth_meas (μ : Measure Z) (x : ℝ) : Measurable (smoothColumn μ V x) :=
  (torusFourierHeat _ _).measurable.comp (h.column_meas μ)


private theorem mixed_int {F G : Z → UnitTorus → ℂ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    {A R : ℝ} (ha : ∀ z q, ‖F z q‖ ≤ A) (hR : 0 ≤ R) (hr : ∀ z q, ‖G z q‖ ≤ R)
    {w : Z → ℝ} (hw : Measurable w) {B : ℝ} (hb : ∀ z, |w z| ≤ B)
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    (∀ z p, Integrable (fun q => (w z:ℂ) * (G z q * conj (F z (q-p)))) volume) ∧
    ∀ p, Integrable (fun y : Z × UnitTorus => (w y.1:ℂ) * (G y.1 y.2 * conj (F y.1 (y.2-p))))
      (μ.prod volume) := by
  constructor
  · intro z p
    have h₁ : Measurable (fun q : UnitTorus => G z q) :=
      (hg).comp (measurable_const.prodMk measurable_id)
    have h₂ : Measurable (fun q : UnitTorus => F z (q-p)) :=
      (hf).comp (measurable_const.prodMk (measurable_id.sub_const p))
    refine (integrable_const (B*(R*A))).mono' (measurable_const.mul
      (h₁.mul (continuous_star.measurable.comp h₂))).aestronglyMeasurable
      (.of_forall fun q => ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hb z) (mul_le_mul (hr z _) (ha z _) (norm_nonneg _) hR)
      (by positivity) ((abs_nonneg _).trans (hb z))
  · intro p
    have h₁ : Measurable (fun y : Z × UnitTorus => G y.1 y.2) := hg
    have h₂ : Measurable (fun y : Z × UnitTorus => F y.1 (y.2-p)) :=
      (hf).comp (measurable_fst.prodMk (measurable_snd.sub_const p))
    refine (integrable_const (B*(R*A))).mono' (((Complex.continuous_ofReal.measurable.comp hw).comp
      measurable_fst).mul (h₁.mul (continuous_star.measurable.comp h₂))).aestronglyMeasurable
      (.of_forall fun ⟨z,q⟩ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hb z) (mul_le_mul (hr z _) (ha z _) (norm_nonneg _) hR)
      (by positivity) ((abs_nonneg _).trans (hb z))

private theorem crossC_int {F G : Z → UnitTorusL2} (hf : Measurable F) (hg : Measurable G)
    {A R : ℝ} (hA : 0 ≤ A) (ha : ∀ z, ‖F z‖ ≤ A) (hr : ∀ z, ‖G z‖ ≤ R)
    {w : Z → ℝ} (hw : Measurable w) {B : ℝ} (hb : ∀ z, |w z| ≤ B)
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    Integrable (fun z => (w z:ℂ) • crossC (F z) (G z)) μ := by
  have hm : AEStronglyMeasurable (fun z => crossC (F z) (G z)) μ :=
    crossC_cont.comp_aestronglyMeasurable (hf.prodMk hg).aestronglyMeasurable
  refine (integrable_const (B*(A*R))).mono'
    ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.smul hm)
    (.of_forall fun z => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hb z) ((crossC_norm _ _).trans (mul_le_mul (ha z) (hr z) (norm_nonneg _) hA))
    (norm_nonneg _) ((abs_nonneg _).trans (hb z))

def mixed (h : Observable V) (g : Observable D) (μ : Measure Z) [IsProbabilityMeasure μ]
    (x : ℝ) {w : Z → ℝ} (hw : Measurable w) {B : ℝ} (hb : ∀ z, |w z| ≤ B) :
    RelativeTerm μ
      (fun z => (w z:ℂ) • correlation (smoothColumn μ V x z) (smoothColumn μ D x z))
      (fun z p q => (w z:ℂ) * (evaluation μ D x z p * conj (evaluation μ V x z q))) := by
  let c (z : Z) := (w z:ℂ) • crossC (smoothColumn μ V x z) (smoothColumn μ D x z)
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · obtain ⟨A,hA,ha⟩ := h.smooth_bound μ x
    obtain ⟨R,hR,hr⟩ := g.smooth_bound μ x
    exact crossC_int (h.smooth_meas μ x) (g.smooth_meas μ x) hA ha hr hw hb μ
  · intro z
    unfold c
    rw [map_smul,crossC_L2]
  · intro z p
    unfold c
    rw [ContinuousMap.smul_apply,smul_eq_mul,crossC_eq _ _ (evaluation_ae μ V x z)
      (evaluation_ae μ D x z),integral_const_mul]
  · obtain ⟨A,_,ha⟩ := h.eval_bound μ x
    obtain ⟨R,hR,hr⟩ := g.eval_bound μ x
    exact (mixed_int (h.eval_meas μ x) (g.eval_meas μ x) ha hR hr hw hb μ).1
  · obtain ⟨A,_,ha⟩ := h.eval_bound μ x
    obtain ⟨R,hR,hr⟩ := g.eval_bound μ x
    exact (mixed_int (h.eval_meas μ x) (g.eval_meas μ x) ha hR hr hw hb μ).2

end Observable
end Critical.Shield.Alarm.Mass
