import Critical.AlarmColumnKernel

/-! Fubini for the actual covariance and centered third moment of
the heated column. Absolute domination here is cutoff-dependent.
Quantitative bounds are imposed only on the resulting point moments. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 260000


variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

private theorem column_swap {T : Type} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {F G H : Z → T → ℂ}
    (hm : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hh : Measurable (Function.uncurry H)) {M A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ z x, ‖F z x‖ ≤ M) (hv : ∀ z x, ‖G z x‖ ≤ A)
    (hw : ∀ z x, ‖H z x‖ ≤ A) :
    (∫ z, ∫ x, F z x * (G z x * conj (H z x)) ∂ν ∂μ) =
      ∫ x, ∫ z, F z x * (G z x * conj (H z x)) ∂μ ∂ν := by
  refine integral_integral_swap ?_
  refine (integrable_const (M*(A*A))).mono'
    (hm.mul (hg.mul (continuous_star.measurable.comp hh))).aestronglyMeasurable
    (.of_forall fun ⟨z,x⟩ => ?_)
  rw [Function.uncurry_apply_pair,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul (hu _ _) (mul_le_mul (hv _ _) (hw _ _) (norm_nonneg _) ha)
    (by positivity) ((norm_nonneg _).trans (hu z x))


def pairValue (F : Z → UnitTorus → ℂ) (p q : UnitTorus) :=
  ∫ z, F z p * conj (F z q) ∂μ

def tripleValue (F : Z → UnitTorus → ℂ) (p q r : UnitTorus) :=
  ∫ z, F z r * (F z p * conj (F z q)) ∂μ

variable {F : Z → UnitTorus → ℂ} (hm : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ z q, ‖F z q‖ ≤ C)
include hm hC hc in
private theorem average_pair {w : Z → ℝ} (hw : Measurable w) {B : ℝ}
    (hb : ∀ z, |w z| ≤ B) (p : UnitTorus) :
    (∫ z, (w z:ℂ) * (∫ q, F z q * conj (F z (q-p))) ∂μ) =
      ∫ q, ∫ z, (w z:ℂ) * (F z q * conj (F z (q-p))) ∂μ := by
  have h₁ : Measurable (fun z : Z × UnitTorus => F z.1 z.2) := hm
  have h₂ : Measurable (fun z : Z × UnitTorus => F z.1 (z.2-p)) :=
    hm.comp (measurable_fst.prodMk (measurable_snd.sub_const p))
  have h := column_swap μ volume (F := fun z _ => (w z:ℂ)) (G := F)
    (H := fun z q => F z (q-p)) ((Complex.continuous_ofReal.measurable.comp hw).comp measurable_fst)
    h₁ h₂ hC (M := B) (fun z _ => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb z)
    hc (fun z _ => hc z _)
  refine Eq.trans ?_ h
  exact integral_congr_ae (.of_forall fun z => (integral_const_mul _ _).symm)

include hm hC hc in
private theorem average_third {w : Z → ℝ} (hw : ∀ z, (∫ r, F z r) = (w z:ℂ))
    (p q : UnitTorus) :
    (∫ z, (w z:ℂ) * (F z q * conj (F z (q-p))) ∂μ) = ∫ r, tripleValue μ F q (q-p) r := by
  have hf (u : UnitTorus) : Measurable (fun z => F z u) := hm.comp (measurable_id.prodMk measurable_const)
  have he (u : UnitTorus) : Measurable (fun z : Z × UnitTorus => F z.1 u) :=
    (hf u).comp measurable_fst
  have h := column_swap μ volume (F := F) (G := fun z _ => F z q)
    (H := fun z _ => F z (q-p)) hm (he _) (he _) hC hc (fun z _ => hc z _) (fun z _ => hc z _)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  rw [← hw z,integral_mul_const]

namespace Observable
variable {V : Z → UnitTorusOperator} (h : Observable V)

include h

theorem marginal_points (x : ℝ) {w : Z → ℝ} (hw : Measurable w)
    {B : ℝ} (hb : ∀ z, |w z| ≤ B) :
    ⇑(marginal μ V x w) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, ∫ z, (w z:ℂ) * (evaluation μ V x z q * conj (evaluation μ V x z (q-p))) ∂μ := by
  obtain ⟨C,hC,hc⟩ := h.eval_bound μ x
  exact (h.marginal_ae μ x hw hb).trans (.of_forall (average_pair μ (h.eval_meas μ x) hC hc hw hb))

theorem pair_formula (x : ℝ) :
    ⇑(covariant μ V x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, pairValue μ (evaluation μ V x) q (q-p) := by
  simpa only [covariant,pairValue,Complex.ofReal_one,one_mul] using
    h.marginal_points μ x (w := fun _ => 1) measurable_const (fun _ => le_refl |(1:ℝ)|)

theorem triple_formula (x : ℝ) :
    ⇑(connectedThird μ V x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, ∫ r, tripleValue μ (evaluation μ V x) q (q-p) r := by
  obtain ⟨C,hC,hc⟩ := h.eval_bound μ x
  obtain ⟨B,hb⟩ := h.center_bound μ
  refine (h.marginal_points μ x (h.center_meas μ) hb).trans (.of_forall fun p => ?_)
  exact integral_congr_ae (.of_forall (average_third μ (h.eval_meas μ x) hC hc
    (h.evaluation_integral μ x) p))

end Observable
end Critical.Shield.Alarm.Mass
