import Critical.TangentSlotBill
import Critical.AnnulusFrozenEquiv
import Critical.AnnulusFrozenDecode

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance slotNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 215000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel Even.Pieces
variable {U : Set UnitTorus}

def InSlot (U : Set UnitTorus) (v : Directions n) : Prop :=
  ∀ j, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → v j x = 0

variable [StandardBorelSpace Ω]

theorem same_scalar {v : Directions n} (hv : InSlot U v) :
    ∀ᵐ z ∂twins W U, scalarSample W v z.1 = scalarSample W v z.2 := by
  filter_upwards [(Twin.first ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae (scalarSample_ae W v),
    (Twin.second ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae (scalarSample_ae W v),
    ae_all_iff.mpr (fun j => twins_agree (W := W) j.val (hv j))] with z h₁ h₂ h
  rw [h₁,h₂]
  change (∑ j : Fin n, W.evaluate (v j) (z.1 j)) = ∑ j : Fin n, W.evaluate (v j) (z.2 j)
  exact Finset.sum_congr rfl fun j _ => h j


local instance slotNoiseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNoiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Fin n → Channel) {j : RealTorusL2 →ₗᵢ[ℝ] Directions n}

theorem same_field (h : ∀ u, InSlot U (j u)) :
    ∀ᵐ z ∂twins W U, Raw.localField W a j z.1 = Raw.localField W a j z.2 := by
  refine agree_dual (μ := twins W U) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j z.1)
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j z.2) ?_
  intro L
  have he := projected_field W j L
  have ht : InSlot U (Channel.project j (probe (fullShift a) L)) := h _
  filter_upwards [(Twin.first ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae he,same_scalar W ht] with z h₁ h₂ hz
  exact h₁.symm.trans (hz.trans h₂)

variable [Nonempty Ω]

theorem same_primitive (h : ∀ u, InSlot U (j u))
    {F : Tape a → ℝ} (hf : Measurable F) (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀) :
    ∀ᵐ z ∂twins W U, primitive W a j F z.1 = primitive W a j F z.2 := by
  refine agree_dual (μ := twins W U) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F z.1)
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F z.2) ?_
  intro L
  have he := integralSample_ae W (X := Raw.localField W a j) (j := j) Filter.EventuallyEq.rfl hf hi L
  filter_upwards [(Twin.first ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae he,same_field W a h] with z h₁ h₂ hz
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  change integralSample W (Raw.localField W a j) F _ z.1 =
    integralSample W (Raw.localField W a j) F _ z.2
  simp only [integralSample,hz]

end Raw
end Critical.Tangent.Cylindrical

