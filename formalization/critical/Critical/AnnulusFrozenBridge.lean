import Critical.AnnulusFrozenCoin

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
local instance annulusFrozenBridgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenBridgeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenBridgeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem conditional_record (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {n : ℕ} (j : Fin n → Channel) {F : Tape → ℝ} (hf : Measurable F)
    (hi : Integrable F (tapeLaw W)) :
    (fun z => (Reveal.firstSlots n).average W F (project W z)) =ᵐ[ν₀]
      (ν₀)[fun z => F (project W z) | MeasurableSpace.comap (Raw.full W j) inferInstance] := by
  let S := Raw.full W j
  let U := Reveal.firstSlots n
  have hm : Measurable[MeasurableSpace.comap S inferInstance] S := Measurable.of_comap_le le_rfl
  have hu : U.info (project W) ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) := (U.front_meas.comp (project_meas W)).comap_le
  have hs : Measurable S := Raw.full_measurable W j
  have hh := U.condition (project_law W) hf hi
  have hk : Integrable (fun z => U.average W F (project W z)) ν₀ := integrable_condExp.congr hh.symm
  have hd : ∀ᵐ z ∂ν₀, U.average W F (Reveal.decode j (S z)) = U.average W F (project W z) := by
    filter_upwards [Reveal.decode_ae W j (U.average_meas W hf)] with z hz
    exact hz.trans (U.average_front W _ _)
  have he := ((U.average_meas W hf).comp ((Reveal.decode_meas j).comp hm)).stronglyMeasurable
  have hI : Integrable (fun z => F (project W z)) ν₀ := ((project_law W).integrable_comp hi.1).mpr hi
  refine ae_eq_condExp_of_forall_setIntegral_eq hs.comap_le hI
    (fun _ _ _ => hk.integrableOn) ?_ (he.aestronglyMeasurable.congr hd)
  intro E hE _
  obtain ⟨C,hC,rfl⟩ := hE
  obtain ⟨u⟩ := realize (Raw.full_test W j)
  obtain ⟨e,he,hv⟩ := u.prefix_record (Raw.full_test W j)
  let D := (e ∘ U.front ∘ project W) ⁻¹' C
  have hD : MeasurableSet[U.info (project W)] D := ⟨e ⁻¹' C,hC.preimage he,rfl⟩
  have hl : S ⁻¹' C =ᵐ[ν₀] D := hv.mono fun _ hz => congrArg (· ∈ C) hz.symm
  rw [setIntegral_congr_set hl,setIntegral_congr_set hl]
  exact (integral_congr_ae (ae_restrict_of_ae hh)).trans (setIntegral_condExp hu hI hD)

end Pieces
end Critical.Tangent.Even
