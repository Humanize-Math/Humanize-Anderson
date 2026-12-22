import Critical.AnnulusFrozenSlot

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
local instance annulusFrozenCoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Critical.Sampling

theorem conditional_coin [IsProbabilityMeasure μ] {D : Type} [MeasurableSpace D]
    {S : α → D} (u : Rebuild μ S) {Y : α → ℝ} (hy : Measurable Y)
    (hB : ∀ z, |Y z| ≤ B) :
    (fun z => u.average Y (S z)) =ᵐ[μ] μ[Y | MeasurableSpace.comap S inferInstance] := by
  have hm : Measurable[MeasurableSpace.comap S inferInstance] S := Measurable.of_comap_le le_rfl
  have hv : Measurable (u.average Y) :=
    ((hy.comp u.law.measurable).stronglyMeasurable.integral_prod_right' (ν:=coin)).measurable
  have hi : Integrable Y μ := (integrable_const B).mono' hy.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB z)
  have hk : Integrable (fun z => u.average Y (S z)) μ := (integrable_const B).mono'
    (hv.comp u.measured).aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using u.bounded hB (S z))
  refine ae_eq_condExp_of_forall_setIntegral_eq u.measured.comap_le hi
    (fun _ _ _ => hk.integrableOn) ?_ (hv.comp hm).stronglyMeasurable.aestronglyMeasurable
  intro E hE _
  obtain ⟨C,hC,rfl⟩ := hE
  let g := C.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hC
  have h₁ : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases h : x ∈ C <;> simp [g,h]
  rw [← integral_indicator (hC.preimage u.measured),← integral_indicator (hC.preimage u.measured)]
  refine Eq.trans ?_ ((u.identity hy hB hg h₁).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    by_cases h : S z ∈ C <;> simp [g,h]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : S z ∈ C <;> simp [g,h]


end Pieces
end Critical.Tangent.Even
