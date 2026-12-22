import Critical.AnnulusSupport

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


namespace LinearNoise

def reduced (J : Lp ℝ 2 ξ →L[ℝ] E) := J.codRestrict (space J) (space_mem J)

omit [MeasurableSpace E] in
theorem reduced_dense (J : Lp ℝ 2 ξ →L[ℝ] E) : DenseRange (reduced J) := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  have hh : x.val ∈ closure (Set.range J) := x.property
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := Metric.mem_closure_iff.mp hh r hr
  exact ⟨m,hm⟩

omit [MeasurableSpace E] in
theorem reduced_norm (J : Lp ℝ 2 ξ →L[ℝ] E) : ‖reduced J‖ = ‖J‖ :=
  le_antisymm ((reduced J).opNorm_le_bound (norm_nonneg _) (fun x => J.le_opNorm x))
    (J.opNorm_le_bound (norm_nonneg (reduced J)) (fun x => (reduced J).le_opNorm x))

open Classical in
def restrict (J : Lp ℝ 2 ξ →L[ℝ] E) (x : E) : space J :=
  if h : x ∈ space J then ⟨x,h⟩ else 0

omit [MeasurableSpace E] in
theorem restrict_val (hx : z ∈ space J) : (restrict J z).val = z := by
  simp [restrict,hx]

variable [BorelSpace E]

theorem restrict_measurable (J : Lp ℝ 2 ξ →L[ℝ] E) : Measurable (restrict J) := by
  classical
  have h : Measurable (fun x : E => if x ∈ space J then x else 0) :=
    Measurable.ite (space_closed J).measurableSet measurable_id measurable_const
  have he : (fun x => (restrict J x).val) = (fun x : E => if x ∈ space J then x else 0) := by
    funext x
    by_cases hx : x ∈ space J <;> simp [restrict,hx]
  exact Measurable.subtype_mk ((show Measurable (fun x => (restrict J x).val) from he.symm ▸ h))

variable [CompleteSpace E] [SecondCountableTopology E]
  (b : LinearNoise W X J) (hi : MemLp X 2 P)

include b hi in
omit [BorelSpace E] in
theorem restricted_value : ∀ᵐ z ∂P, (restrict J (X z)).val = X z :=
  (b.supported hi).mono fun _ hz => restrict_val hz

def restricted (b : LinearNoise W X J) (hi : MemLp X 2 P) :
    LinearNoise W (restrict J ∘ X) (reduced J) where
  measured := (restrict_measurable J).comp b.measured
  code i := (b.code i).comp (space J).subtypeL
  embedding := b.embedding.comp (MeasurableEmbedding.subtype_coe (space_closed J).measurableSet)
  f := b.f
  shift := b.shift
  observed i := by
    filter_upwards [b.observed i,b.restricted_value hi] with z hz he
    change b.code i (restrict J (X z)).val = _
    rw [he,hz]

end LinearNoise
end Critical.Tangent.Cylindrical
