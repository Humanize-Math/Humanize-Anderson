import Critical.AnnulusInputs

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance orbitSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}


open Shield.Method.Vary.Lens.Annular

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
    {X : Ω → E} {W R : Ω → Operator} {K : ℝ} {I : H →L[ℝ] E}
    {s : Tangent.Region μ Y N U}
open Shield.Method.Vary
open ProbabilityTheory
local notation "γ" => gaussianReal 0 1


variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

def Spin.push (c : Spin s X I a) (F : E →L[ℝ] E') :
    Spin s (F ∘ X) (F.comp I) a where
  line := F ∘ c.line
  scalar := by
    filter_upwards [c.scalar] with b hb
    filter_upwards [hb] with t ht
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_add, map_smul] using
      congrArg F ht
  localPart := F ∘ c.localPart
  fresh := F ∘ c.fresh
  measurable := F.continuous.comp_stronglyMeasurable c.measurable
  square := by
    refine (c.square.const_mul (‖F‖^2)).mono'
      ((F.continuous.comp_stronglyMeasurable c.measurable).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Function.comp_apply,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) _
  gaussian := fun L => c.gaussian (L.comp F)
  turn := by
    filter_upwards [c.turn] with t ht
    filter_upwards [ht] with p hp
    constructor
    · simpa only [Function.comp_apply,map_add,map_smul,map_sub] using congrArg F hp.1
    filter_upwards [hp.2] with u hu
    exact ⟨by simpa only [Function.comp_apply,map_add,map_smul,map_sub] using congrArg F hu.1,
      by simpa only [Function.comp_apply,map_add,map_smul] using congrArg F hu.2⟩

end Critical.Tangent.Cylindrical

