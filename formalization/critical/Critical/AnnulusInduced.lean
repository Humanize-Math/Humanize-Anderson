import Critical.AnnulusIndependent

/-! The Gaussian field on an isometrically included region has the white noise law. -/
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


namespace Gauss

variable (d : Gauss P H) {ι : Type}

theorem finite_sum (t : Finset ι) (c : ι → ℝ) (u : ι → H) :
    ∀ᵐ z ∂P, d.read (∑ i ∈ t, c i • u i) z = ∑ i ∈ t, c i * d.read (u i) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    filter_upwards [d.scalar 0 0] with z hz
    simpa using hz
  | @insert i t hi ih =>
    filter_upwards [ih,d.scalar (c i) (u i),d.linear (c i • u i) (∑ j ∈ t,c j • u j)] with z hz hm ha
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,hz,hm]

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P]

private theorem sums [Fintype ι] (ℓ : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ c : ι → ℝ, ∀ x : ι → ℝ, ℓ x = ∑ i, c i * x i := by
  classical
  refine ⟨fun i => ℓ (Pi.single i 1),fun x => ?_⟩
  have he : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg ℓ he

def induced (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) (W : WhiteNoiseLaw ξ Q) :
    WhiteNoiseLaw ξ P where
  evaluate u := d.read (k u)
  measurable_evaluate _ := d.measurable _
  finiteLaw := by
    intro ι _ f
    obtain ⟨n,a,h,ha⟩ := W.finiteLaw f
    refine ⟨n,a,Eq.trans ?_ h,ha⟩
    refine law_of_dual fun ℓ => ?_
    have hp : Measurable (fun z i => d.read (k (f i)) z) :=
      measurable_pi_lambda _ fun _ => d.measurable _
    have hq : Measurable (fun z i => W.evaluate (f i) z) :=
      measurable_pi_lambda _ fun _ => W.measurable_evaluate _
    rw [Measure.map_map ℓ.continuous.measurable hp,Measure.map_map ℓ.continuous.measurable hq]
    obtain ⟨c,hc⟩ := sums ℓ
    have hu := d.finite_sum Finset.univ c (fun i => k (f i))
    have hv := (ofWhite W).finite_sum Finset.univ c f
    let x := ∑ i, c i • f i
    have he : P.map (d.read (k x)) = Q.map ((ofWhite W).read x) := by
      rw [d.law,(ofWhite W).law,k.norm_map]
    refine Eq.trans ?_ (he.trans ?_)
    · apply Measure.map_congr
      filter_upwards [hu] with z hz
      unfold x
      rw [Function.comp_apply,hc,map_sum]
      simpa only [map_smul] using hz.symm
    · apply Measure.map_congr
      filter_upwards [hv] with z hz
      rw [Function.comp_apply,hc]
      exact hz

end Gauss
end Critical.Tangent.Cylindrical

