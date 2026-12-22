import Critical.AnnulusConditional

/-! Weighted conditional expectation for the Gaussian resampling construction. -/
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



namespace Conditional


variable {I : H →L[ℝ] E} {T : Ω → E} {F g : E → ℝ} {M K : ℝ}

theorem centered_identity (h : d.Test T I)
    (e : d.Test X ((I.comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint))
    (hf : Measurable F) (hb : ∀ x, |F x| ≤ M)
    (hg : Measurable g) (hk : ∀ x, |g x| ≤ K) :
    (∫ z, g (X z) * center P T X F (X z) ∂P) =
      (∫ z, g (X z) * F (T z) ∂P) - (∫ z, g (X z) ∂P) * (∫ z, F (T z) ∂P) := by
  let G (q : E × E) := g q.1 * F (q.1 + q.2)
  let V (p : Ω × Ω) := (X p.1,T p.2 - X p.2)
  have hm : Measurable G :=
    (hg.comp measurable_fst).mul (hf.comp (measurable_fst.add measurable_snd))
  have hv : Measurable V := e.measured.prodMap (h.measured.sub e.measured)
  have hi : Integrable (fun p => G (V p)) (P.prod P) := by
    refine (integrable_const (K*M)).mono' (hm.comp hv).aestronglyMeasurable
      (.of_forall fun p => ?_)
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hk _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hk (V p).1))
  have hu : Integrable (fun z => g (X z)) P :=
    (integrable_const K).mono' (hg.comp e.measured).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hk _)
  have he : (∫ p, G (V p) ∂P.prod P) = (∫ z, g (X z) * F (T z) ∂P) := by
    have hh : (P.prod P).map V = P.map (fun z => (X z,T z-X z)) :=
      (Measure.map_prod_map _ _ e.measured (h.measured.sub e.measured)).symm.trans (h.separate e).symm
    rw [← integral_map hv.aemeasurable hm.aestronglyMeasurable,hh,
      integral_map (e.measured.prodMk (h.measured.sub e.measured)).aemeasurable
        hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [G]
    rw [add_comm,sub_add_cancel]
  rw [← he,integral_prod _ hi,← integral_mul_const,← integral_sub hi.integral_prod_left
    (hu.mul_const _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,V,center,integral_const_mul,mul_sub]

end Conditional
end Critical.Tangent.Cylindrical

