import Critical.AnnulusPacket

/-! The auxiliary scalar used by the local OU primitive and the local
sample have a unique joint distribution, also for invisible directions. -/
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


theorem Gauss.Test.pair_law {Y : S → E} {D : Gauss Q H} {I : H →L[ℝ] E}
    (hx : d.Test X I) (hy : D.Test Y I) (v : H) :
    P.map (fun x => (X x,d.read v x)) = Q.map (fun x => (Y x,D.read v x)) := by
  refine law_of_dual fun L => ?_
  let l := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c := L (0,1)
  have he (a : E) (b : ℝ) : L (a,b) = l a + c*b := by
    change L (a,b) = L (a,0) + L (0,1)*b
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
    simp
  rw [Measure.map_map L.continuous.measurable (hx.measured.prodMk (d.measurable v)),
    Measure.map_map L.continuous.measurable (hy.measured.prodMk (D.measurable v))]
  have ha : P.map (d.read (probe I l + c • v)) = Q.map (D.read (probe I l + c • v)) := by
    rw [d.law,D.law]
  refine Eq.trans ?_ (ha.trans ?_)
  · apply Measure.map_congr
    filter_upwards [d.linear (probe I l) (c • v),hx.linear l,d.scalar c v] with z h₁ h₂ h₃
    rw [Function.comp_apply,he,h₁,h₂,h₃]
  · apply Measure.map_congr
    filter_upwards [D.linear (probe I l) (c • v),hy.linear l,D.scalar c v] with z h₁ h₂ h₃
    rw [Function.comp_apply,he,h₁,h₂,h₃]

theorem FreshNoise.local_law [IsProbabilityMeasure (P.map X)]
    (r : FreshNoise ξ (P.map X) J)
    (hx : d.Test X (J.comp k.toContinuousLinearMap.adjoint)) (v : Lp ℝ 2 ξ) :
    ((P.map X).prod coin).map (fun z => (z.1,r.W.evaluate v z)) =
      P.map (fun z => (X z,d.read (k v) z)) := by
  have h₁ : (Gauss.ofWhite r.W).Test Prod.fst J := ⟨measurable_fst,r.reads⟩
  have h₂ : (Gauss.ofWhite (d.induced k r.W)).Test X J := by
    refine ⟨hx.measured,fun ℓ => ?_⟩
    change ∀ᵐ z ∂P, d.read (k (probe J ℓ)) z = _
    rw [← Projection.local_probe]
    exact hx.linear ℓ
  exact h₁.pair_law h₂ v

end Critical.Tangent.Cylindrical

