import Critical.AnnulusLocalFormula

/-! Simultaneous versions of a field parametrized by arbitrary offsets. -/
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

private theorem versions_separator 


 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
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


variable {Γ : Type} [MeasurableSpace Γ]

omit [IsProbabilityMeasure P] in
theorem joint_sections (Y : Γ → Ω → E)
    (h : ∀ L : E →L[ℝ] ℝ, ∃ f : Γ × Ω → ℝ, Measurable f ∧
      ∀ t, ∀ᵐ z ∂P, f (t,z) = L (Y t z)) :
    ∃ V : Γ × Ω → E, Measurable V ∧ ∀ t, ∀ᵐ z ∂P, V (t,z) = Y t z := by
  obtain ⟨ℓ,hℓ⟩ := versions_separator E
  let c (x : E) (i : ℕ) := ℓ i x
  let g := Function.extend c id (fun _ => (0:E))
  have hg : Measurable g := hℓ.measurable_extend measurable_id measurable_const
  have he (x : E) : g (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:E)) x
  choose f hf hv using fun i => h (ℓ i)
  refine ⟨fun p => g (fun i => f i p),hg.comp (measurable_pi_lambda _ hf),fun t => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => hv i t)] with z hz
  exact (congrArg g (show (fun i => f i (t,z)) = c (Y t z) from funext hz)).trans (he _)

omit [MeasurableSpace E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem projection_probe (L : E →L[ℝ] ℝ) (I : H →L[ℝ] E)
    (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) :
    probe (I.comp k.toContinuousLinearMap) L =
      k.toContinuousLinearMap.adjoint (probe I L) := by
  apply ext_inner_left ℝ
  intro u
  rw [probe_eval,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    probe_eval]

end Critical.Tangent.Cylindrical

