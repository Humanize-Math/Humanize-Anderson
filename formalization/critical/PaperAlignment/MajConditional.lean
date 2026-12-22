import PaperAlignment.MajPaper

/-! Conditional mean for a vector-valued function of all levels, with the
unrevealed coordinates replaced by a single independent copy. -/
noncomputable section
namespace Critical.Majorant.Resampling
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

variable {α Ω : Type} [m₀ : MeasurableSpace α] [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {μ : Measure α}

variable (U : Reveal) (W) {F : Pieces.Tape → H}

def average (F : Pieces.Tape → H) (x : Pieces.Tape) :=
  ∫ d, F (U.splice (x,d)) ∂tapeLaw W

theorem average_meas (hf : StronglyMeasurable F) : StronglyMeasurable (average W U F) :=
  (hf.comp_measurable U.splice_meas).integral_prod_right'

theorem average_front (x : Pieces.Tape) (F : Pieces.Tape → H) :
    average W U F (U.front x) = average W U F x := by
  apply integral_congr_ae
  exact .of_forall fun d => congrArg F (U.splice_front (x,d))

omit m₀ in
theorem revealed {g : α → Pieces.Tape} (hf : StronglyMeasurable F) :
    StronglyMeasurable[U.info g] (fun z => average W U F (g z)) := by
  have hm : Measurable[U.info g] (U.front ∘ g) := Measurable.of_comap_le le_rfl
  have he : (fun z => average W U F (g z)) = average W U F ∘ (U.front ∘ g) :=
    funext fun _ => (average_front W U _ F).symm
  rw [he]
  exact (average_meas W U hf).comp_measurable hm

variable {W}

omit [CompleteSpace H] in
private theorem map_integral {g : α → Pieces.Tape} (hg : MeasurePreserving g μ (tapeLaw W))
    (hf : StronglyMeasurable F) : (∫ z, F (g z) ∂μ) = ∫ x, F x ∂tapeLaw W := by
  rw [← hg.map_eq,integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]

theorem condition [IsProbabilityMeasure μ] {g : α → Pieces.Tape}
    (hg : MeasurePreserving g μ (tapeLaw W))
    (hf : StronglyMeasurable F) (hi : Integrable F (tapeLaw W)) :
    (fun z => average W U F (g z)) =ᵐ[μ] μ[fun z => F (g z) | U.info g] := by
  have h₀ : U.info g ≤ m₀ := (U.front_meas.comp hg.measurable).comap_le
  let Z (z : α × Pieces.Tape) := U.splice (g z.1,z.2)
  have hz : MeasurePreserving Z (μ.prod (tapeLaw W)) (tapeLaw W) :=
    (U.refresh W).law.comp (hg.prod (MeasurePreserving.id _))
  have hk : Integrable (fun z => F (Z z)) (μ.prod (tapeLaw W)) :=
    (hz.integrable_comp hi.1).mpr hi
  refine ae_eq_condExp_of_forall_setIntegral_eq h₀ ((hg.integrable_comp hi.1).mpr hi)
    (fun _ _ _ => hk.integral_prod_left.integrableOn) ?_
    (revealed W U hf).aestronglyMeasurable
  intro S hS _
  obtain ⟨B,hB,rfl⟩ := hS
  let D := U.front ⁻¹' B
  have hd : MeasurableSet D := hB.preimage U.front_meas
  have hm := hf.indicator hd
  have he := (map_integral hz hm).trans (map_integral hg hm).symm
  have hi' := hi.indicator hd
  rw [integral_prod (fun z => D.indicator F (Z z)) ((hz.integrable_comp hi'.1).mpr hi')] at he
  rw [← integral_indicator (h₀ _ (show MeasurableSet[U.info g] ((U.front ∘ g) ⁻¹' B)
      from ⟨B,hB,rfl⟩)),← integral_indicator (hB.preimage (U.front_meas.comp hg.measurable))]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    have hu (d : Pieces.Tape) : U.front (Z (z,d)) = U.front (g z) := U.front_splice (g z,d)
    by_cases h : U.front (g z) ∈ B <;>
      simp only [Set.indicator,D,Set.mem_preimage,Function.comp_apply,hu,h,if_true,
        if_false,integral_zero,average,Z]
  · apply integral_congr_ae
    filter_upwards with z
    by_cases h : U.front (g z) ∈ B <;> simp [D,Set.indicator,h]


#print axioms condition
end Critical.Majorant.Resampling
