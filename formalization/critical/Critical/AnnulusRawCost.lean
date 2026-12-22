import Critical.AnnulusTermCost

/-! Uniform cost after summing active pairs and averaging over offsets. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

namespace Motion
variable {Γ I : Type} [MeasurableSpace Γ] (b : Motion Ω Γ I H)
  {ρ : Measure Γ} [IsFiniteMeasure ρ]

omit [MeasurableSpace Γ] in
theorem finite_cost (t : Γ) (hs : UnitSecond)
    (h : ∀ p ∈ b.active t, ‖b.h t p.2‖ = 1 ∧ ∃ c : b.chart μ t p,
      c.Regular ∧ ∀ v, ‖c.includeLocal v‖ = ‖v‖) :
    Integrable (fun z => ‖b.raw t z‖^2) μ ∧ (∫ z, ‖b.raw t z‖^2 ∂μ) ≤ b.expense μ t := by
  have hh (p) (hp : p ∈ b.active t) :
      Integrable (fun z => ‖b.term t p z‖^2) μ ∧
        (∫ z, ‖b.term t p z‖^2 ∂μ) ≤ b.amount μ t p := by
    obtain ⟨ha,c,hc,hv⟩ := h p hp
    exact c.pair_square hc hs hv ha _
  have hm : AEStronglyMeasurable (b.raw t) μ := by
    refine Finset.aestronglyMeasurable_sum (f:=b.term t) (b.active t) fun p hp => ?_
    obtain ⟨_,c,hc,_⟩ := h p hp
    exact aestronglyMeasurable_const.smul
      ((hc.1.aestronglyMeasurable.smul aestronglyMeasurable_const).sub
        (hc.2.1.aestronglyMeasurable.smul hc.2.2.1))
  have hi := (integrable_finset_sum (b.active t) (fun p hp => (hh p hp).1)).const_mul
    ((b.active t).card:ℝ)
  have he (z) : ‖b.raw t z‖^2 ≤
      ((b.active t).card:ℝ) * ∑ p ∈ b.active t, ‖b.term t p z‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq)
  have hr := hi.mono' (hm.norm.pow 2) (.of_forall fun z => by
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact he z)
  refine ⟨hr,(integral_mono hr hi he).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun p hp => (hh p hp).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => (hh p hp).2)
    (Nat.cast_nonneg _)

theorem average_cost (hs : UnitSecond)
    (hm : AEStronglyMeasurable (fun p : Ω × Γ => b.raw p.2 p.1) (μ.prod ρ))
    {M : ℝ} (hb : ∀ᵐ t ∂ρ, b.expense μ t ≤ M)
    (h : ∀ᵐ t ∂ρ, ∀ p ∈ b.active t, ‖b.h t p.2‖ = 1 ∧ ∃ c : b.chart μ t p,
      c.Regular ∧ ∀ v, ‖c.includeLocal v‖ = ‖v‖) [IsFiniteMeasure μ] :
    Integrable (fun p : Ω × Γ => ‖b.raw p.2 p.1‖^2) (μ.prod ρ) ∧
      (∫ p, ‖b.raw p.2 p.1‖^2 ∂μ.prod ρ) ≤ ρ.real univ * M := by
  have ht := h.mono fun t he => b.finite_cost t hs he
  have he : ∀ᵐ t ∂ρ, (∫ z, ‖b.raw t z‖^2 ∂μ) ≤ M :=
    (ht.and hb).mono fun _ hz => hz.1.2.trans hz.2
  have hm' : AEStronglyMeasurable (fun t => ∫ z, ‖b.raw t z‖^2 ∂μ) ρ :=
    ((hm.norm.pow 2).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
  have hv := (integrable_const M).mono' hm' (he.mono fun t hh => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hh)
  have hi : Integrable (fun p : Ω × Γ => ‖b.raw p.2 p.1‖^2) (μ.prod ρ) := by
    refine (integrable_prod_iff' (hm.norm.pow 2)).mpr ⟨ht.mono fun _ hx => hx.1,?_⟩
    simpa only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)] using hv
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  exact (integral_mono_ae hv (integrable_const M) he).trans_eq
    ((integral_const M).trans (smul_eq_mul _ _))

end Motion
end Critical.Tangent

