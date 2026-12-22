import Critical.AnnulusUnpack
import Critical.AnnulusInputs

/-! The scalar line and the local Gaussian block in a single disintegration. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {B : Type} [MeasurableSpace B] [NormedAddCommGroup B] [BorelSpace B]
  [SecondCountableTopology B] [BorelSpace E] [SecondCountableTopology E]
  {β : Measure B} [IsProbabilityMeasure β] {μ : Measure E} [IsProbabilityMeasure μ]
local notation "γ" => gaussianReal 0 1

structure Factorization (P : Measure Ω) (β : Measure B) (μ : Measure E) where
  env : Ω → B
  code : Ω → E
  scalar : Ω → ℝ
  law : MeasurePreserving (fun z => ((env z,code z),scalar z)) P ((β.prod μ).prod γ)

namespace Factorization

variable (f : Factorization P β μ)

def unpack (q : ((ℝ × B) × E) × ℝ) : ((B × E) × ℝ) × ℝ :=
  (((q.1.1.2,q.1.2),q.2),q.1.1.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [BorelSpace B] [SecondCountableTopology B] [BorelSpace E] [SecondCountableTopology E] in
theorem unpack_law :
    MeasurePreserving unpack (((coin.prod β).prod μ).prod γ) (((β.prod μ).prod γ).prod coin) :=
  Measure.measurePreserving_swap.comp
    ((measurePreserving_prodAssoc coin (β.prod μ) γ).comp
      ((measurePreserving_prodAssoc coin β μ).prod
        (show MeasurePreserving id γ γ from ⟨measurable_id,Measure.map_id⟩)))

structure Chart (f : Factorization P β μ) where
  sample : ((ℝ × B) × E) × ℝ → Ω
  law : MeasurePreserving sample (((coin.prod β).prod μ).prod γ) P
  observed : ∀ᵐ p ∂((coin.prod β).prod μ).prod γ,
    f.env (sample p) = p.1.1.2 ∧ f.code (sample p) = p.1.2 ∧ f.scalar (sample p) = p.2

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P]

omit [NormedSpace ℝ E] in
theorem exists_chart : Nonempty f.Chart := by
  obtain ⟨g,hg,h⟩ := reconstruct f.law
  refine ⟨g ∘ unpack,hg.comp unpack_law,?_⟩
  filter_upwards [unpack_law.quasiMeasurePreserving.ae h] with p hp
  exact ⟨congrArg (fun q => q.1.1) hp,congrArg (fun q => q.1.2) hp,congrArg Prod.snd hp⟩

end Factorization

end Critical.Tangent.Cylindrical

