import Critical.AnnulusAtlasMotion

/-! Disjoint raw projections give independent Gaussian lines and the exact rotation. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasProjectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasProjectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasProjectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)


theorem single (t : Γ) (p : I × I) (hp : p ∈ d.active) :
    ∃ b : (v.motion W d).chart ν₀ t p, b.Regular ∧
      (∀ w, ‖b.includeLocal w‖ = ‖w‖) ∧ Nonempty (Spin b (record W a) (Channel.inject a)
        (d.h p.2 t)) := by
  let k := d.region p.1 t
  let X := Raw.localField W a k
  let g := v.F W d p.1 t
  let q := Raw.localizedSlot W a k (d.unit t _ hp) (d.perpendicular t _ hp)
  have ht := (Raw.local_test W a k).measured
  have hm : Measurable g :=
    (v.measured_F W d p.1).comp (measurable_const.prodMk measurable_id)
  have hs : Integrable (fun x => g x^2) ((ν₀).map X) :=
    (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable
      ht.aemeasurable).mpr (v.price W d p.1 t).1
  have hc : (∫ x, g x ∂(ν₀).map X) = 0 := by
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact (v.price W d p.1 t).2.1
  have hy : Measurable ((v.realize W d).Y p.1 t) :=
    ((v.realize W d).tested p.1).comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (scalarSample W (d.h p.2 t)) :=
    (scalarSample_measurable W (d.measured p.2)).comp (measurable_const.prodMk measurable_id)
  exact q.slot_norm W (Raw.local_square W a k) hm hs hc hy hn
    ((v.realize W d).local_test p.1 t) (scalarSample_ae W _) ((v.realize W d).identity p.1 t)

theorem measured_raw :
    StronglyMeasurable (fun z : (ℕ → Ω) × Γ => (v.motion W d).raw z.2 z.1) := by
  refine Finset.stronglyMeasurable_sum (f:=fun p (z : (ℕ → Ω) × Γ) =>
    (v.motion W d).term z.2 p z.1) d.active fun p _ => ?_
  have h₁ := (((v.realize W d).tested p.1).comp measurable_swap).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun z : (ℕ → Ω) × Γ => d.h p.2 z.2) :=
    (d.measured p.2).comp_measurable measurable_snd
  have h₃ := ((scalarSample_measurable W (d.measured p.2)).comp measurable_swap).stronglyMeasurable
  have h₄ := ((v.realize W d).moved p.1).comp_measurable measurable_swap
  have hc : StronglyMeasurable (fun _ : (ℕ → Ω) × Γ => -d.weight p.1 p.2/d.denom p.1) :=
    stronglyMeasurable_const
  exact hc.smul ((h₁.smul h₂).sub (h₃.smul h₄))

variable {ρ : Measure Γ} [IsProbabilityMeasure ρ]

theorem pack (ha : 1 ≤ A) :
    ∃ c : (v.motion W d).Charts ν₀ ρ,
      ρ.real univ * (∫ x, ‖(v.motion W d).raw x.2 x.1‖^2 ∂(ν₀).prod ρ) ≤ Real.exp (52*A) ∧
      ∀ᵐ t ∂ρ, ∀ p, ∀ hp : p ∈ d.active,
        Nonempty (Spin (c.cell t p hp) (record W a) (Channel.inject a) (d.h p.2 t)) := by
  choose c hc he hspin using v.single W d
  have hM : ∀ᵐ t ∂ρ, (v.motion W d).expense ν₀ t ≤ Real.exp (48*A) := by
    filter_upwards with t
    refine (v.motion W d).expense_bound ha t d.count d.coeff ?_
    intro p _
    refine Eq.trans_le ?_ (v.price W d p.1 t).2.2
    exact integral_congr_ae (((v.realize W d).local_test p.1 t).mono
      fun _ hz => congrArg (· ^2) hz)
  have hh := (v.measured_raw W d).aestronglyMeasurable (μ:=(ν₀).prod ρ)
  obtain ⟨hi,hb⟩ := (v.motion W d).average_cost (unit_second W) hh hM (.of_forall fun t p hp =>
    ⟨d.unit t p hp,c t p hp,hc t p hp,he t p hp⟩)
  have hr : ρ.real univ ≤ Real.exp (2*A) := by
    rw [measureReal_def,measure_univ,ENNReal.toReal_one]
    exact Real.one_le_exp (by linarith only [ha])
  exact ⟨⟨c,.of_forall hc,hh,hi⟩,(mul_le_mul_of_nonneg_left hb measureReal_nonneg).trans
    (Motion.price_bound hr),.of_forall hspin⟩

end Readings
end Raw
end Critical.Tangent.Cylindrical

