import Critical.AnnulusInduced

/-! The Gaussian line argument for disjoint directions and centered local measurements. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [IsProbabilityMeasure P] [StandardBorelSpace Ω] [Nonempty Ω]
    {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    (W' : WhiteNoiseLaw ξ Q) 

namespace Gauss.Test

include W' in
theorem have_fresh (h : d.Test X (J.comp k.toContinuousLinearMap.adjoint)) (hi : MemLp X 2 P) :
    Nonempty (FreshNoise ξ (P.map X) J) := by
  let Z := d.induced k W'
  have hx : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ z ∂P, Z.evaluate (probe J ℓ) z = ℓ (X z) := by
    intro ℓ
    change ∀ᵐ z ∂P, d.read (k (probe J ℓ)) z = _
    rw [← Projection.local_probe]
    exact h.linear ℓ
  obtain ⟨g,hg,he⟩ := reconstruct (show MeasurePreserving X P (P.map X) from ⟨h.measured,rfl⟩)
  refine ⟨Z.pullback hg,?_,rotation h.measured (fun ℓ => ⟨_,hx ℓ⟩),?_⟩
  · intro ℓ
    filter_upwards [hg.quasiMeasurePreserving.ae (hx ℓ),he] with z hz ht
    exact hz.trans (congrArg ℓ ht)
  · exact (integrable_map_measure (measurable_id.norm.pow_const 2).aestronglyMeasurable
      h.measured.aemeasurable).mpr
      ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)

/-- The primitive depends only on the local code, not on the outside
coordinate or on the test direction. -/
def ou (h : d.Test X (J.comp k.toContinuousLinearMap.adjoint)) (hi : MemLp X 2 P)
    (g : E → ℝ) (z : Ω) : H :=
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map h.measured.aemeasurable
  k ((Classical.choice (h.have_fresh W' hi)).potential g (X z))

end Gauss.Test

namespace Projection

variable [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]
  {Y N : Ω → ℝ} {U : Ω → H} {g : E → ℝ}

theorem slot (p : Projection d T I a k X J) (hi : MemLp X 2 P)
    (hg : Measurable g) (hs : Integrable (fun x => g x ^ 2) (P.map X))
    (hc : (∫ x, g x ∂P.map X) = 0)
    (hy : Measurable Y) (hn : Measurable N)
    (he : Y =ᵐ[P] fun z => g (X z)) (hN : N =ᵐ[P] d.read a)
    (hU : U =ᵐ[P] p.localTest.ou W' hi g) :
    ∃ b : Tangent.Region P Y N U, b.Regular ∧ Nonempty (Spin b T I a) := by
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map p.localTest.measured.aemeasurable
  letI : IsProbabilityMeasure (P.map p.exterior) :=
    isProbabilityMeasure_map p.exterior_measurable.aemeasurable
  let b : Block P (P.map p.exterior) (P.map X) ξ J Y N U :=
    ⟨Classical.choice (p.localTest.have_fresh W' hi),p.factors,g,k.toContinuousLinearMap,
      hg,hs,hc,he,hN,hU⟩
  obtain ⟨c⟩ := b.f.exists_chart
  refine ⟨b.region c,b.regular c hy hn,b.spin c ⟨p.F,?_,?_⟩⟩
  · ext v
    exact p.directions v
  · refine .of_forall fun z => ?_
    change T z = p.exterior z + p.F (X z) + d.read a z • I a
    unfold exterior
    abel

end Projection
end Critical.Tangent.Cylindrical

