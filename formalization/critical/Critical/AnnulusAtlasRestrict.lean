import Critical.AnnulusAtlasDecode

/-! The local Gaussian tape is measurable with respect to the full raw noise record. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasRestrictFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasRestrictSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasRestrictBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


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



variable (a : Fin n → Channel) (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)

theorem read_local (u : Directions n) :
    ∀ᵐ z ∂ν₀, read a u (Raw.localField W a k z) = (joint W n).read (project k u) z := by
  have he : (∑ i : Fin n, (coord n i).adjoint (u i)) = u := by
    apply ext_inner_left ℝ
    intro w
    rw [inner_sum,PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right,coord_apply]
  have hf : (∑ i, projectSlot k i (u i)) = project k u := by
    simp only [projectSlot,ContinuousLinearMap.comp_apply,← map_sum,he,project]
    rfl
  have ht := (joint W n).finite_sum Finset.univ (fun _ => 1)
    (fun i => projectSlot k i (u i))
  simp only [one_smul,one_mul,hf] at ht
  filter_upwards [ht,ae_all_iff.mpr (fun i => read_local_slot W a k i (u i))] with z hz hs
  rw [hz]
  exact Finset.sum_congr rfl fun i _ => hs i

theorem restrict_from_source :
    ∃ V : Tape a → Tape a, Measurable V ∧
      ∀ᵐ z ∂ν₀, V (full W a z) = Raw.localField W a k z := by
  obtain ⟨ℓ,hℓ⟩ := separating (Tape a)
  let c (x : Tape a) (i : ℕ) := ℓ i x
  let g := Function.extend c id (fun _ => (0:Tape a))
  have hg : Measurable g := hℓ.measurable_extend measurable_id measurable_const
  have he (x : Tape a) : g (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:Tape a)) x
  let u (i : ℕ) := project k (probe (fullShift a) (ℓ i))
  have hu (i : ℕ) : ∀ᵐ z ∂ν₀, read a (u i) (full W a z) = ℓ i (Raw.localField W a k z) := by
    have hh := (Raw.local_test W a k).linear (ℓ i)
    rw [Projection.local_probe,projection_probe] at hh
    filter_upwards [read_full W a (u i),hh] with z hz ht
    exact hz.trans ht
  refine ⟨fun x => g (fun i => read a (u i) x),
    hg.comp (measurable_pi_lambda _ fun i => read_measurable a (u i)),?_⟩
  filter_upwards [ae_all_iff.mpr hu] with z hz
  exact (congrArg g (show (fun i => read a (u i) (full W a z)) =
    c (Raw.localField W a k z) from funext hz)).trans (he _)

end Raw
end Critical.Tangent.Cylindrical

