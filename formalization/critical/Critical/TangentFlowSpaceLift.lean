import Critical.AnnulusSlot

/-! Reuse the original angular derivative when independent Gaussian channels are appended. -/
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

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {D : Gauss P L} {M : L →L[ℝ] B}

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [IsProbabilityMeasure P] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem extend_test (te : d.Test X (J.comp k.toContinuousLinearMap.adjoint))
    (e : H →ₗᵢ[ℝ] L) (r : ∀ u, D.read (e u) =ᵐ[P] d.read u) :
    D.Test X (J.comp (e.comp k).toContinuousLinearMap.adjoint) := by
  refine ⟨te.measured,fun ℓ => ?_⟩
  rw [local_probe]
  have he := te.linear ℓ
  rw [local_probe] at he
  exact (r _).trans he

theorem extended_slot
    (te : d.Test X (J.comp k.toContinuousLinearMap.adjoint))
    (e : H →ₗᵢ[ℝ] L) (r : ∀ u, D.read (e u) =ᵐ[P] d.read u)
    (test : D.Test T M) (hI : ∀ u, M (e u) = I u)
    (F : E →L[ℝ] B) (hf : ∀ u, F (J u) = I (k u))
    (ha : ‖a‖ = 1) (hk : ∀ u, ⟪k u,a⟫_ℝ = 0)
    (hi : MemLp X 2 P)
    (hg : Measurable g) (hs : Integrable (fun x => g x ^ 2) (P.map X))
    (hc : (∫ x, g x ∂P.map X) = 0)
    (hy : Measurable Y) (hn : Measurable N)
    (he : Y =ᵐ[P] fun z => g (X z)) (hN : N =ᵐ[P] d.read a)
    (hU : U =ᵐ[P] te.ou W' hi g) :
    ∃ b : Tangent.Region P Y N U, b.Regular ∧
      (∀ v, ‖b.includeLocal v‖ = ‖v‖) ∧ Nonempty (Spin b T I a) := by
  let p : Projection D T M (e a) (e.comp k) X J :=
    ⟨test,extend_test te e r,(e.norm_map _).trans ha,
      fun u => (e.inner_map_map _ _).trans (hk u),F,fun u => (hf u).trans (hI _).symm⟩
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map te.measured.aemeasurable
  letI : IsProbabilityMeasure (P.map p.exterior) :=
    isProbabilityMeasure_map p.exterior_measurable.aemeasurable
  let b : Block P (P.map p.exterior) (P.map X) ξ J Y N U :=
    ⟨Classical.choice (te.have_fresh W' hi),p.factors,g,k.toContinuousLinearMap,
      hg,hs,hc,he,hN.trans (r _).symm,hU⟩
  obtain ⟨c⟩ := b.f.exists_chart
  refine ⟨b.region c,b.regular c hy hn,fun v => k.norm_map v,b.spin c ⟨F,?_,?_⟩⟩
  · ext v
    exact hf v
  · refine .of_forall fun z => ?_
    change T z = p.exterior z + F (X z) + D.read (e a) z • I a
    change T z = T z - F (X z) - D.read (e a) z • M (e a) + F (X z) + _
    rw [hI]
    abel

end Projection
end Critical.Tangent.Cylindrical



