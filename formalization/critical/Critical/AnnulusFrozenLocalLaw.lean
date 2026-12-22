import Critical.AnnulusFrozenDecode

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
local instance annulusFrozenLocalLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical
open scoped ScoreNoise ContinuousMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {S T : (ℕ → Ω) → E} {J : Channel.Directions n →L[ℝ] E}

theorem Realizer.reveal (u : Realizer W S) (h : (Channel.joint W n).Test S J)
    (U : Reveal)
    (ht : ∀ L : E →L[ℝ] ℝ, ∀ᵐ z ∂ν₀, scalar (U.slice (probe J L)) (project W z) = L (T z)) :
    ∀ᵐ z ∂(ν₀).prod (ν₀),
      u.read (U.splice (project W z.1,project W z.2)) = T z.1 + (S z.2-T z.2) := by
  let g (z : (ℕ → Ω) × (ℕ → Ω)) := U.splice (project W z.1,project W z.2)
  have hg : MeasurePreserving g ((ν₀).prod (ν₀)) (tapeLaw W) :=
    (U.refresh W).law.comp ((project_law W).prod (project_law W))
  refine agree_dual (X := u.read ∘ g) (Y := fun z => T z.1 + (S z.2-T z.2)) ?_
  intro L
  have hh : ∀ᵐ x ∂ν₀, scalar (probe J L) (project W x) = L (S x) := h.linear L
  filter_upwards [hg.quasiMeasurePreserving.ae (u.scalar_eq h L),
    U.scalar_splice (W := W) (probe J L),
    Measure.quasiMeasurePreserving_fst.ae (ht L),Measure.quasiMeasurePreserving_snd.ae (ht L),
    Measure.quasiMeasurePreserving_snd.ae hh] with z hz hs ha hb hc
  change _ = L (u.read (g z)) at hz
  rw [Function.comp_apply,← hz,map_add,map_sub]
  exact hs.trans (by rw [ha,hb,hc])

local instance annulusFrozenLocalLawSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenLocalLawBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem Realizer.local_field {j : Fin n → Channel} (u : Realizer W (Raw.full W j))
    {w : Cylindrical.Local.Window n} (hw : w.OpenSlot) :
    let T := Raw.localField W j (Cylindrical.Local.Window.includeNoise hw)
    ∀ᵐ z ∂(ν₀).prod (ν₀),
      u.read ((Reveal.ofWindow w).splice (project W z.1,project W z.2)) =
        T z.1 + (Raw.full W j z.2-T z.2) := by
  intro T
  apply u.reveal (Raw.full_test W j) (Reveal.ofWindow w)
  intro L
  have he := (Raw.local_test W j (Cylindrical.Local.Window.includeNoise hw)).linear L
  rw [Projection.local_probe,projection_probe] at he
  rw [Reveal.slice_eq,← Cylindrical.Local.Window.restrict_eq hw]
  exact he

end Pieces
end Critical.Tangent.Even
