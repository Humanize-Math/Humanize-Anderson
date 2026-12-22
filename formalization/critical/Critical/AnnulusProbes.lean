import Critical.AnnulusCovariance
import FixedMass.PairedWhiteNoiseCoordinate
import Critical.AnnulusRegion

/-! Local Gaussian rotations are determined by their scalar observations. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable [BorelSpace E]

theorem law_of_probes {I : Type} (x : I → E →L[ℝ] ℝ)
    (emb : MeasurableEmbedding (fun z i => x i z))
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ L : E →L[ℝ] ℝ, μ.map L = ν.map L) : μ = ν := by
  let c (z : E) (i : I) := x i z
  have hc : MeasurableEmbedding c := emb
  have h (s : Finset I) : μ.map (s.restrict ∘ c) = ν.map (s.restrict ∘ c) := by
    let Y (z : E) : EuclideanSpace ℝ s :=
      (WithLp.equiv 2 (s → ℝ)).symm (s.restrict (c z))
    have hr : Measurable (s.restrict : (I → ℝ) → (s → ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : I)
    have hy : Measurable Y :=
      (PiLp.continuous_equiv_symm 2 (fun _ : s => ℝ)).measurable.comp
        (hr.comp hc.measurable)
    have hh : μ.map Y = ν.map Y := by
      apply Measure.ext_of_charFun
      funext t
      let g (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
      have hg : Continuous g := Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)
      have ht : Continuous (fun z : EuclideanSpace ℝ s => ⟪z,t⟫_ℝ) :=
        continuous_id.inner continuous_const
      have hw : (fun z => ⟪z,t⟫_ℝ) ∘ Y =
          ⇑(∑ i : s, t i • x (i : I)) := by
        ext z
        simp [Y,c,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
          ContinuousLinearMap.sum_apply,mul_comm]
      change (∫ y, g ⟪y,t⟫_ℝ ∂μ.map Y) = ∫ y, g ⟪y,t⟫_ℝ ∂ν.map Y
      rw [← integral_map ht.measurable.aemeasurable hg.aestronglyMeasurable,
        ← integral_map ht.measurable.aemeasurable hg.aestronglyMeasurable,
        Measure.map_map ht.measurable hy,Measure.map_map ht.measurable hy,hw,he]
    let D := (WithLp.equiv 2 (s → ℝ))
    have hd : Measurable D := (PiLp.continuous_equiv 2 (fun _ : s => ℝ)).measurable
    have hu := congrArg (Measure.map D) hh
    rw [Measure.map_map hd hy,Measure.map_map hd hy] at hu
    exact hu
  have hm : μ.map c = ν.map c := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : I => ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro S hS
      obtain ⟨j,A,hA,rfl⟩ := (mem_measurableCylinders _).mp hS
      have hr : Measurable (j.restrict : (I → ℝ) → (j → ℝ)) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply (i : I)
      rw [cylinder,← Measure.map_apply hr hA,← Measure.map_apply hr hA,
        Measure.map_map hr hc.measurable,Measure.map_map hr hc.measurable,h]
    · have h₀ := congrArg (fun M : Measure ℝ => M univ) (he 0)
      simpa only [Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,
        Measure.map_apply (ContinuousLinearMap.continuous (0 : E →L[ℝ] ℝ)).measurable
          MeasurableSet.univ] using h₀
  ext s hs
  have hh := congrArg (fun M : Measure (I → ℝ) => M (c '' s)) hm
  dsimp only at hh
  rw [Measure.map_apply hc.measurable (hc.measurableSet_image' hs),
    Measure.map_apply hc.measurable (hc.measurableSet_image' hs),
    Set.preimage_image_eq _ hc.injective] at hh
  exact hh


variable [SecondCountableTopology E] [CompleteSpace E]

theorem law_of_dual {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ L : E →L[ℝ] ℝ, μ.map L = ν.map L) : μ = ν := by
  choose x h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  have hc : Continuous (fun z i => x i z) := continuous_pi fun i => (x i).continuous
  refine law_of_probes x (hc.measurableEmbedding ?_) he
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

end Critical.Tangent.Cylindrical

