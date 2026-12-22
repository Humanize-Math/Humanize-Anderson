import Critical.AnnulusDirections
import Critical.ScoreNoiseDecode
import PAM4D.NoiseLinear
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
    {X : Ω → E} {J : RealTorusL2 →L[ℝ] E}


/-- A smoothed white noise recorded via countably many linear evaluations.
The Cameron--Martin operator need not have dense range in the ambient space. -/
structure LinearNoise {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} (W : WhiteNoiseLaw ξ P)
    (X : Ω → E) (J : Lp ℝ 2 ξ →L[ℝ] E) where
  measured : Measurable X
  code : ℕ → E →L[ℝ] ℝ
  embedding : MeasurableEmbedding (fun x i => code i x)
  f : ℕ → Lp ℝ 2 ξ
  shift : ∀ m i, code i (J m) = ⟪m,f i⟫_ℝ
  observed : ∀ i, ∀ᵐ z ∂P, code i (X z) = W.evaluate (f i) z

namespace LinearNoise
open ScoreNoise
variable (b : LinearNoise W X J) [IsProbabilityMeasure P]
    [BorelSpace E]

include b in
theorem move (m : RealTorusL2) :
    (P.map X).map (fun x => x + J m) = (tilt W m).map X := by
  let c (x : E) (i : ℕ) := b.code i x
  have hc : MeasurableEmbedding c := b.embedding
  have ha : Measurable (fun x : E => x + J m) := measurable_id.add_const _
  have hb : ∀ᵐ z ∂P, ∀ i, b.code i (X z) = W.evaluate (b.f i) z :=
    ae_all_iff.mpr b.observed
  have hd : tilt W m ≪ P := withDensity_absolutelyContinuous _ _
  have he : ((P.map X).map (fun x => x + J m)).map c = ((tilt W m).map X).map c := by
    rw [Measure.map_map hc.measurable ha,Measure.map_map (hc.measurable.comp ha) b.measured,
      Measure.map_map hc.measurable b.measured]
    refine Eq.trans ?_ ((translation W m b.f).symm.trans ?_)
    · refine Measure.map_congr (hb.mono fun z hz => ?_)
      funext i
      exact (map_add (b.code i) (X z) (J m)).trans (congrArg₂ (· + ·) (hz i) (b.shift m i))
    · refine Measure.map_congr ((hb.filter_mono hd.ae_le).mono fun z hz => ?_)
      exact funext fun i => (hz i).symm
  ext s hs
  have hh := congrArg (fun μ : Measure (ℕ → ℝ) => μ (c '' s)) he
  dsimp only at hh
  rw [Measure.map_apply hc.measurable (hc.measurableSet_image' hs),
    Measure.map_apply hc.measurable (hc.measurableSet_image' hs),
    Set.preimage_image_eq _ hc.injective] at hh
  exact hh

include b in
theorem allowed (m : RealTorusL2) : Allowed (P.map X) (J m) := by
  intro r
  refine ⟨measurable_id.add_const _,?_⟩
  rw [← map_smul,b.move]
  exact (show tilt W (r • m) ≪ P from withDensity_absolutelyContinuous _ _).map b.measured

include b in
theorem rich [SecondCountableTopology E] (hd : DenseRange J) : Rich (P.map X) := by
  let S := Set.range J
  letI : Nonempty S := ⟨⟨_,Set.mem_range_self (f:=J) 0⟩⟩
  have hr : DenseRange (Subtype.val : S → E) := by
    rw [DenseRange,Subtype.range_val]
    exact hd
  refine ⟨_,hr.comp (denseRange_denseSeq S) continuous_subtype_val,?_⟩
  intro n
  obtain ⟨m,hm⟩ := (denseSeq S n).property
  rw [Function.comp_apply,← hm]
  exact b.allowed m

end LinearNoise
end Critical.Tangent.Cylindrical
