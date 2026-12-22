import Critical.AlarmColumnFubini
import Critical.AlarmColumnCosts

/-! The two-sided costs at an insertion are expressed by differences
of the point moments, keeping each sample on the same underlying tape.
These formulae need no independent copy of either retained operator. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance colChangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance colChangesProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance colChangesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000


variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]


namespace Observable
variable {V U : Z → UnitTorusOperator} (h : Observable V)
    {T : Type} [MeasurableSpace T] {a b c : T → UnitTorus}

private theorem eval_comp {F : Z → UnitTorus → ℂ}
    (hm : Measurable (Function.uncurry F)) (ha : Measurable a) :
    Measurable (fun p : T × Z => F p.2 (a p.1)) :=
  hm.comp (measurable_snd.prodMk (ha.comp measurable_fst))

private theorem pair_integrable {F : Z → UnitTorus → ℂ} (hm : Measurable (Function.uncurry F))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z q, ‖F z q‖ ≤ B) (p : UnitTorus) :
    Integrable (fun q => pairValue μ F q (q-p)) := by
  have he := (eval_comp hm (measurable_id (α := UnitTorus))).mul
    (continuous_star.measurable.comp (eval_comp hm (measurable_id.sub_const p)))
  have hi : Integrable (fun a : UnitTorus × Z => F a.2 a.1 * conj (F a.2 (a.1-p)))
      ((volume : Measure UnitTorus).prod μ) := by
    refine (integrable_const (B*B)).mono' he.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) hB
  exact hi.integral_prod_left

private theorem triple_integrable {F : Z → UnitTorus → ℂ} (hm : Measurable (Function.uncurry F))
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ z q, ‖F z q‖ ≤ B)
    {ν : Measure T} [IsFiniteMeasure ν] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Integrable (fun t => tripleValue μ F (a t) (b t) (c t)) ν := by
  have he := (eval_comp hm hc).mul ((eval_comp hm ha).mul
    (continuous_star.measurable.comp (eval_comp hm hb)))
  have hi : Integrable (fun p : T × Z => F p.2 (c p.1) * (F p.2 (a p.1) * conj (F p.2 (b p.1))))
      (ν.prod μ) := by
    refine (integrable_const (B*(B*B))).mono' he.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hu _ _) (mul_le_mul (hu _ _) (hu _ _) (norm_nonneg _) hB)
      (by positivity) hB
  exact hi.integral_prod_left

include h

theorem pair_int (x : ℝ) (p : UnitTorus) :
    Integrable (fun q => pairValue μ (evaluation μ V x) q (q-p)) := by
  obtain ⟨B,hB,hb⟩ := h.eval_bound μ x
  exact pair_integrable μ (h.eval_meas μ x) hB hb p

theorem triple_int (x : ℝ) {ν : Measure T} [IsFiniteMeasure ν] (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) :
    Integrable (fun t => tripleValue μ (evaluation μ V x) (a t) (b t) (c t)) ν := by
  obtain ⟨B,hB,hu⟩ := h.eval_bound μ x
  exact triple_integrable μ (h.eval_meas μ x) hB hu ha hb hc

theorem pair_diff (g : Observable U) (x : ℝ) :
    ⇑(covariant μ V x - covariant μ U x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, pairValue μ (evaluation μ V x) q (q-p) - pairValue μ (evaluation μ U x) q (q-p) := by
  filter_upwards [h.pair_formula μ x,g.pair_formula μ x,
    Lp.coeFn_sub (covariant μ V x) (covariant μ U x)] with p hp hq hr
  rw [hr,Pi.sub_apply,hp,hq,integral_sub (h.pair_int μ x p) (g.pair_int μ x p)]

theorem triple_diff (g : Observable U) (x : ℝ) :
    ⇑(connectedThird μ V x - connectedThird μ U x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, ∫ r, tripleValue μ (evaluation μ V x) q (q-p) r -
        tripleValue μ (evaluation μ U x) q (q-p) r := by
  filter_upwards [h.triple_formula μ x,g.triple_formula μ x,
    Lp.coeFn_sub (connectedThird μ V x) (connectedThird μ U x)] with p hp hq hr
  have hi {V : Z → UnitTorusOperator} (v : Observable V) :
      Integrable (fun q => ∫ r, tripleValue μ (evaluation μ V x) q (q-p) r) :=
    (v.triple_int μ x (ν := (volume : Measure UnitTorus).prod volume)
      measurable_fst (measurable_fst.sub_const p) measurable_snd).integral_prod_left
  rw [hr,Pi.sub_apply,hp,hq,← integral_sub (hi h) (hi g)]
  apply integral_congr_ae
  filter_upwards with q
  exact (integral_sub
    (h.triple_int μ x (a := fun _ => q) (b := fun _ => q-p)
      measurable_const measurable_const measurable_id)
    (g.triple_int μ x (a := fun _ => q) (b := fun _ => q-p)
      measurable_const measurable_const measurable_id)).symm

end Observable

variable {V U : Z → UnitTorusOperator}

structure PointChange (V U : Z → UnitTorusOperator) (x κ A : ℝ) : Prop where
  positive : 0 ≤ A
  pair : ∀ p q, ‖pairValue μ (evaluation μ V x) p q - pairValue μ (evaluation μ U x) p q‖ ≤
    (A / Real.exp x^4) * radial κ (Real.exp x) (p-q)
  cubic : ∀ p q r, ‖tripleValue μ (evaluation μ V x) p q r - tripleValue μ (evaluation μ U x) p q r‖ ≤
    (A / Real.exp x^6) * radial κ (Real.exp x) (p-q) * radial κ (Real.exp x) (r-p)

theorem PointChange.bounds {x κ C A : ℝ} (e : PointChange μ V U x κ A) (d : SpatialCost κ C)
    (h : Observable V) (g : Observable U) :
    LocalizedCost x (C*A) (covariant μ V x - covariant μ U x) ∧
    volumeCost (connectedThird μ V x - connectedThird μ U x) ≤ radiusTime x * (C^2*A) :=
  ⟨d.pair (F := fun p q => pairValue μ (evaluation μ V x) p q - pairValue μ (evaluation μ U x) p q)
    (h.pair_diff μ g x) e.positive e.pair,
    d.triple (F := fun p q r => tripleValue μ (evaluation μ V x) p q r -
      tripleValue μ (evaluation μ U x) p q r) (h.triple_diff μ g x) e.positive e.cubic⟩

end Critical.Shield.Alarm.Mass
