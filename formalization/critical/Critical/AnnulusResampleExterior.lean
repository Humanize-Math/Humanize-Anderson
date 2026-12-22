import Critical.AnnulusRealized

/-! Independent resampling of the exterior of a projected Gaussian tape. -/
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


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [IsProbabilityMeasure P] 
    {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    (W' : WhiteNoiseLaw ξ Q) 


namespace Gauss.Test

variable {I : H →L[ℝ] E} {T : Ω → E}

theorem separate (h : d.Test T I)
    (e : d.Test X ((I.comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint)) :
    P.map (fun z => (X z,T z-X z)) = (P.map X).prod (P.map (fun z => T z-X z)) := by
  refine d.split e.measured (h.measured.sub e.measured) fun l r => ?_
  let F (u : E →L[ℝ] ℝ) := k.toContinuousLinearMap.adjoint (probe I u)
  have he (u) : ∀ᵐ z ∂P, d.read (k (F u)) z = u (X z) := by
    have hu := e.linear u
    rw [Projection.local_probe,projection_probe] at hu
    exact hu
  refine ⟨k (F l),probe I r-k (F r),?_,he l,?_⟩
  · rw [inner_sub_right,k.inner_map_map]
    exact sub_eq_zero.mpr (ContinuousLinearMap.adjoint_inner_right
      k.toContinuousLinearMap (F l) (probe I r)).symm
  · filter_upwards [d.subtract (probe I r) (k (F r)),h.linear r,he r] with z hz ht hv
    rw [hz,ht,hv,map_sub]

theorem replace_exterior (h : d.Test T I)
    (e : d.Test X ((I.comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint)) :
    (P.prod P).map (fun z => X z.1 + (T z.2-X z.2)) = P.map T := by
  let G (p : E × E) := p.1 + p.2
  have hm : Measurable G := measurable_fst.add measurable_snd
  have he := congrArg (fun m => Measure.map G m) (h.separate e).symm
  dsimp only at he
  rw [Measure.map_prod_map _ _ e.measured (h.measured.sub e.measured),
    Measure.map_map hm (e.measured.prodMap (h.measured.sub e.measured)),
    Measure.map_map hm (e.measured.prodMk (h.measured.sub e.measured))] at he
  refine he.trans (Measure.map_congr (.of_forall fun z => ?_))
  change X z + (T z-X z) = T z
  abel

end Gauss.Test
end Critical.Tangent.Cylindrical

