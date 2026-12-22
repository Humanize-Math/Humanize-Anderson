import Critical.AnnulusDisjoint

/-! The inclusion used by a disjoint Gaussian region preserves the local norm. -/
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

namespace Projection

variable [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]
  {Y N : Ω → ℝ} {U : Ω → H} {g : E → ℝ}

theorem slot_norm (p : Projection d T I a k X J) (hi : MemLp X 2 P)
    (hg : Measurable g) (hs : Integrable (fun x => g x ^ 2) (P.map X))
    (hc : (∫ x, g x ∂P.map X) = 0)
    (hy : Measurable Y) (hn : Measurable N)
    (he : Y =ᵐ[P] fun z => g (X z)) (hN : N =ᵐ[P] d.read a)
    (hU : U =ᵐ[P] p.localTest.ou W' hi g) :
    ∃ b : Tangent.Region P Y N U, b.Regular ∧ (∀ v, ‖b.includeLocal v‖ = ‖v‖) ∧ Nonempty (Spin b T I a) := by
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map p.localTest.measured.aemeasurable
  letI : IsProbabilityMeasure (P.map p.exterior) :=
    isProbabilityMeasure_map p.exterior_measurable.aemeasurable
  let b : Block P (P.map p.exterior) (P.map X) ξ J Y N U :=
    ⟨Classical.choice (p.localTest.have_fresh W' hi),p.factors,g,k.toContinuousLinearMap,
      hg,hs,hc,he,hN,hU⟩
  obtain ⟨c⟩ := b.f.exists_chart
  refine ⟨b.region c,b.regular c hy hn,fun v => k.norm_map v,b.spin c ⟨p.F,?_,?_⟩⟩
  · ext v
    exact p.directions v
  · refine .of_forall fun z => ?_
    change T z = p.exterior z + p.F (X z) + d.read a z • I a
    unfold exterior
    abel

end Projection
end Critical.Tangent.Cylindrical

