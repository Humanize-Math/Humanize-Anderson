import Critical.SeedMix
import Critical.CellBudget

/-! Assemble a site estimate after the independent refresh.
The factorized reference integral lives on a product space.
Its second marginal is the law of the actual partially inserted
operator, with the same Bernoulli parameter for every cell. -/
noncomputable section
namespace Critical.Seed
open MeasureTheory ProbabilityTheory
set_option maxHeartbeats 450000

section
variable {Z T : Type} [MeasurableSpace Z] [MeasurableSpace T]
  (μ : Measure Z) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem event_prob (E : Set Z) :
    (μ.prod ν).real (Prod.fst ⁻¹' E) = μ.real E := by
  have he : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set T) := by ext; simp
  rw [Measure.real,he,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem independent {E : Set Z} (hE : MeasurableSet E) :
    IndepFun (Prod.fst ⁻¹' E |>.indicator (fun _ => (1:ℝ))) Prod.snd (μ.prod ν) := by
  have h : IndepFun Prod.fst Prod.snd (μ.prod ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod,Measure.map_snd_prod,
      measure_univ,measure_univ,one_smul,one_smul]
    exact Measure.map_id
  exact h.comp (measurable_const.indicator hE) measurable_id

theorem product_gain {E : Set Z} (hE : MeasurableSet E) (w : T → ℝ) :
    (∫ z, (Prod.fst ⁻¹' E |>.indicator (fun _ => (1:ℝ))) z * w z.2 ∂μ.prod ν) =
      μ.real E * ∫ z, w z ∂ν := by
  rw [show (Prod.fst ⁻¹' E |>.indicator (fun _ => (1:ℝ))) =
      (fun z : Z × T => E.indicator (fun _ => (1:ℝ)) z.1) from rfl,
    integral_prod_mul,integral_indicator_const _ hE,smul_eq_mul,mul_one]

end

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {μ : Measure Z}
  [IsProbabilityMeasure μ] {t c p : ℝ} (l : UnitLevel μ n) (N : ℝ)

def reference (ht : t ∈ Set.Icc (0:ℝ) 1) (D : Fin n → Set Z)
    (w : Fin n → Cells.Mask n → Z → ℝ) (err : Fin n → ℝ)
    (hp : 0 ≤ p) (hD : ∀ i, MeasurableSet (D i)) (hprob : ∀ i, μ.real (D i) ≤ p)
    (hm : ∀ i x, Measurable (w i x)) (hi : ∀ i x, Integrable (w i x) μ)
    (hn : ∀ i x z, 0 ≤ w i x z)
    (ho : ∀ x z, TraceOverlap (fun i => w i x z) (1+l.Y N x z) c)
    (hs : ∀ i, Nonempty (SiteAverage (Cells.mean (siteMean μ l.R i) t)
      (μ.real (D i) * Cells.mean (fun x => ∫ ω, w i x ω ∂μ) t) (err i))) :
    SiteEstimate (traceMean μ (l.Y N)) (siteMean μ l.R) t (c*p) (∑ i, err i) := by
  let ν := mix μ n t
  letI : IsProbabilityMeasure ν := mix_probability μ n ht
  exact {
    Ω := Z × (Cells.Mask n × Z)
    T := Cells.Mask n × Z
    μ := μ.prod ν
    ν := ν
    source := inferInstance
    reference := inferInstance
    D := fun i => Prod.fst ⁻¹' D i
    refresh := fun _ => Prod.snd
    w := fun i => Function.uncurry (w i)
    Z := Ztrace l N
    p := p
    c := c
    err := err
    positive := hp
    activation := fun i => (hD i).preimage measurable_fst
    measurable := fun _ => measurable_snd
    law := fun _ => by rw [Measure.map_snd_prod,measure_univ,one_smul]
    independent := fun i => independent μ ν (hD i)
    probability := fun i => (event_prob μ ν _).trans_le (hprob i)
    weight_measurable := fun i => joint (hm i)
    weight_integrable := fun i => (mixed ht (hm i) (hi i)).1
    weight_nonneg := fun i z => hn i z.1 z.2
    integrable := (trace_mix l N ht).1
    nonneg := fun z => add_nonneg zero_le_one (l.nonnegative N _ _)
    geometry := fun z => ho z.1 z.2
    expectation := (trace_mix l N ht).2
    single := fun i => by
      rw [product_gain μ ν (hD i)]
      unfold ν
      rw [(mixed ht (hm i) (hi i)).2]
      exact hs i
    relative := le_rfl
    additive := le_rfl }

end Critical.Seed
