import Critical.AnnulusDisjoint

/-! Gaussian arrays are unchanged in law by a common isometric change of basis. -/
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


namespace Gauss

variable [IsProbabilityMeasure P] {ι : Type} (d : Gauss P H)
  (R : H →ₗᵢ[ℝ] H) (g : ι → H)

def array (z : Ω) (i : ι) := d.read (g i) z

omit [CompleteSpace H] [IsProbabilityMeasure P] in
theorem array_measurable : Measurable (d.array g) :=
  measurable_pi_lambda _ fun _ => d.measurable _

private theorem decomposition [Fintype ι] (ℓ : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ c : ι → ℝ, ∀ x : ι → ℝ, ℓ x = ∑ i, c i * x i := by
  classical
  refine ⟨fun i => ℓ (Pi.single i 1),fun x => ?_⟩
  have he : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg ℓ he


omit [CompleteSpace H] in
theorem finite_law [Fintype ι] :
    P.map (d.array (R ∘ g)) = P.map (d.array g) := by
  refine law_of_dual fun ℓ => ?_
  rw [Measure.map_map ℓ.continuous.measurable (d.array_measurable _),
    Measure.map_map ℓ.continuous.measurable (d.array_measurable _)]
  obtain ⟨c,hc⟩ := decomposition ℓ
  let x := ∑ i, c i • g i
  have he : P.map (d.read (R x)) = P.map (d.read x) := by
    rw [d.law,d.law,R.norm_map]
  refine Eq.trans ?_ (he.trans ?_)
  · apply Measure.map_congr
    filter_upwards [d.finite_sum Finset.univ c (R ∘ g)] with z hz
    unfold x
    rw [Function.comp_apply,hc,map_sum]
    simpa only [map_smul,array,Function.comp_apply] using hz.symm
  · apply Measure.map_congr
    filter_upwards [d.finite_sum Finset.univ c g] with z hz
    rw [Function.comp_apply,hc]
    exact hz

omit [CompleteSpace H] in
theorem array_law :
    P.map (d.array (R ∘ g)) = P.map (d.array g) := by
  have hx := d.array_measurable (R ∘ g)
  have hy := d.array_measurable g
  apply ext_of_generate_finite (measurableCylinders (fun _ : ι => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,A,hA,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (ι → ℝ) → (j → ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : ι)
    rw [cylinder,← Measure.map_apply hr hA,← Measure.map_apply hr hA,
      Measure.map_map hr hx,Measure.map_map hr hy]
    exact congrArg (fun M : Measure (j → ℝ) => M A)
      (d.finite_law R (fun i : j => g i))
  · rw [Measure.map_apply hx MeasurableSet.univ,Measure.map_apply hy MeasurableSet.univ,
      preimage_univ,preimage_univ]

end Gauss
end Critical.Tangent.Cylindrical

