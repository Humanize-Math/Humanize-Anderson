import Critical.AnnulusFrozenCoding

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
local instance annulusFrozenSlotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {S : (ℕ → Ω) → E} {J : Channel.Directions n →L[ℝ] E}

theorem Reveal.first_slice (v : Channel.Directions n) :
    (Reveal.firstSlots n).slice v = v := by
  ext i : 1
  exact Reveal.prefix_part i.isLt (v i)

theorem Realizer.prefix_record (u : Realizer W S) (h : (Channel.joint W n).Test S J) :
    ∃ e : Tape → E, Measurable e ∧
      ∀ᵐ z ∂ν₀, e ((Reveal.firstSlots n).front (project W z)) = S z := by
  let U := Reveal.firstSlots n
  have he := u.reveal h (T:=S) U (by
    intro L
    rw [show U.slice (probe J L) = probe J L from Reveal.first_slice _]
    exact h.linear L)
  obtain ⟨d,hd⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)).exists
  refine ⟨fun x => u.read (U.splice (x,project W d)),
    u.meas.comp (U.splice_meas.comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [hd] with z hz
  rw [U.splice_front (project W z,project W d)]
  simpa only [Prod.swap,sub_self,add_zero] using hz

end Pieces
end Critical.Tangent.Even
