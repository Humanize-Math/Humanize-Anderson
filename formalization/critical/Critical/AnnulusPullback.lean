import Critical.AnnulusOrbitLaw

/-! An isometry of the noise directions acts on every recorded Gaussian test without requiring a point action on samples. -/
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


variable [IsProbabilityMeasure P] [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]

private theorem separating (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] :
    ∃ ℓ : ℕ → E →L[ℝ] ℝ, MeasurableEmbedding (fun z i => ℓ i z) := by
  choose x h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  have hc : Continuous (fun z i => x i z) := continuous_pi fun i => (x i).continuous
  refine ⟨x,hc.measurableEmbedding ?_⟩
  intro u v huv
  by_contra hn
  let w := u-v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt w (half_pos hw)
  have hx : x i w = 0 := by
    rw [show w = u-v from rfl,map_sub,sub_eq_zero]
    exact congrFun huv i
  have hh := (x i).le_opNorm (w - denseSeq E i)
  rw [map_sub,hx,zero_sub,norm_neg,h₂,Real.norm_eq_abs] at hh
  change |‖denseSeq E i‖| ≤ _ at hh
  rw [abs_of_nonneg (norm_nonneg _)] at hh
  have hu := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (h₁ i))
  rw [dist_eq_norm] at hi
  linarith only [norm_sub_norm_le w (denseSeq E i),hu,hi]

namespace Gauss.Test

theorem orbit (h : d.Test T I) (R : H →ₗᵢ[ℝ] H) :
    ∃ U : Ω → B, Measurable U ∧ P.map U = P.map T ∧
      ∀ ℓ : B →L[ℝ] ℝ, ∀ᵐ z ∂P, d.read (R (probe I ℓ)) z = ℓ (U z) := by
  obtain ⟨ℓ,hℓ⟩ := separating B
  let c (x : B) (i : ℕ) := ℓ i x
  let g (i : ℕ) := probe I (ℓ i)
  let f := Function.extend c id (fun _ => (0:B))
  have hf : Measurable f := hℓ.measurable_extend measurable_id measurable_const
  have he (x : B) : f (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:B)) x
  have ho : ∀ᵐ z ∂P, f (d.array g z) = T z := by
    filter_upwards [ae_all_iff.mpr (fun i => h.linear (ℓ i))] with z hz
    exact (congrArg f (show d.array g z = c (T z) from funext hz)).trans (he _)
  refine ⟨f ∘ d.array (R ∘ g),hf.comp (d.array_measurable _),?_,?_⟩
  · rw [← Measure.map_map hf (d.array_measurable _),d.array_law,
      Measure.map_map hf (d.array_measurable _)]
    exact Measure.map_congr ho
  intro L
  let F : Option ℕ → H
    | none => probe I L
    | some i => g i
  have hu : ∀ᵐ x ∂P.map (d.array F), x none = L (f (fun i => x (some i))) := by
    refine (ae_map_iff (d.array_measurable _).aemeasurable (measurableSet_eq_fun
      (measurable_pi_apply none) (L.continuous.measurable.comp
        (hf.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (some i)))))).mpr ?_
    filter_upwards [ho,h.linear L] with z hz hi
    exact hi.trans (congrArg L hz.symm)
  rw [← d.array_law R F] at hu
  exact (show MeasurePreserving (d.array (R ∘ F)) P (P.map (d.array (R ∘ F))) from
    ⟨d.array_measurable _,rfl⟩).quasiMeasurePreserving.ae hu

end Gauss.Test
end Critical.Tangent.Cylindrical

