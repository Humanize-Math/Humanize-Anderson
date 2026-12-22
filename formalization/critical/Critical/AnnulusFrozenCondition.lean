import Critical.AnnulusFrozenSplice

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenConditionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

namespace Reveal

variable (U : Reveal) (W) {F : Tape → ℝ}

def average (F : Tape → ℝ) (x : Tape) :=
  ∫ d, F (U.splice (x,d)) ∂tapeLaw W

theorem average_meas (hf : Measurable F) : Measurable (U.average W F) :=
  (hf.comp U.splice_meas).stronglyMeasurable.integral_prod_right'.measurable

theorem average_front (x : Tape) (F : Tape → ℝ) :
    U.average W F (U.front x) = U.average W F x := by
  apply integral_congr_ae
  exact .of_forall fun d => congrArg F (U.splice_front (x,d))

def info (g : α → Tape) : MeasurableSpace α :=
  MeasurableSpace.comap (U.front ∘ g) inferInstance

omit m₀ in
theorem revealed {g : α → Tape} (hf : Measurable F) :
    Measurable[U.info g] (fun z => U.average W F (g z)) := by
  have hm : Measurable[U.info g] (U.front ∘ g) := Measurable.of_comap_le le_rfl
  have he : (fun z => U.average W F (g z)) = U.average W F ∘ (U.front ∘ g) :=
    funext fun _ => (U.average_front W _ F).symm
  rw [he]
  exact (U.average_meas W hf).comp hm

variable {W}

private theorem map_integral {g : α → Tape} (hg : MeasurePreserving g μ (tapeLaw W))
    (hf : Measurable F) : (∫ z, F (g z) ∂μ) = ∫ x, F x ∂tapeLaw W := by
  rw [← hg.map_eq,integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]

theorem condition [IsProbabilityMeasure μ] {g : α → Tape}
    (hg : MeasurePreserving g μ (tapeLaw W))
    (hf : Measurable F) (hi : Integrable F (tapeLaw W)) :
    (fun z => U.average W F (g z)) =ᵐ[μ] μ[fun z => F (g z) | U.info g] := by
  have h₀ : U.info g ≤ m₀ := (U.front_meas.comp hg.measurable).comap_le
  let Z (z : α × Tape) := U.splice (g z.1,z.2)
  have hz : MeasurePreserving Z (μ.prod (tapeLaw W)) (tapeLaw W) :=
    (U.refresh W).law.comp (hg.prod (MeasurePreserving.id _))
  have hk : Integrable (fun z => F (Z z)) (μ.prod (tapeLaw W)) :=
    (hz.integrable_comp hi.1).mpr hi
  refine ae_eq_condExp_of_forall_setIntegral_eq h₀ ((hg.integrable_comp hi.1).mpr hi)
    (fun _ _ _ => hk.integral_prod_left.integrableOn) ?_
    (U.revealed W hf).stronglyMeasurable.aestronglyMeasurable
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
    have hu (d : Tape) : U.front (Z (z,d)) = U.front (g z) := U.front_splice (g z,d)
    by_cases h : U.front (g z) ∈ B <;>
      simp only [Set.indicator,D,Set.mem_preimage,Function.comp_apply,hu,h,if_true,
        if_false,integral_zero,average,Z]
  · apply integral_congr_ae
    filter_upwards with z
    by_cases h : U.front (g z) ∈ B <;> simp [D,Set.indicator,h]

end Reveal
end Pieces
end Critical.Tangent.Even
