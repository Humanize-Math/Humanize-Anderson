import Critical.AnnulusAtlasProjection
import Critical.TransitArcLegRead

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance legObserveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance legObserveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legObserveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ : Type} [MeasurableSpace Γ]
variable {a : Fin n → Channel} {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}


open Shield.Alarm.OffBall LinearFlow.Meter


theorem scalar_info (u : Directions n) :
    Measurable[(rawInfo W univ).space] ((joint W n).read u) := by
  letI : MeasurableSpace (ℕ → Ω) := (rawInfo W univ).space
  change Measurable (fun z : ℕ → Ω => ∑ i : Fin n, W.evaluate (u i) (z i))
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact raw_test_measurable W (U:=univ) (f:=u i) i.val
    (.of_forall fun x hx => (hx (mem_univ x)).elim)

private theorem noise_separator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem info_by_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Y : (ℕ → Ω) → E}
    (h : ∀ L : E →L[ℝ] ℝ, ∃ f : (ℕ → Ω) → ℝ, Measurable[(rawInfo W univ).space] f ∧
      ∀ᵐ z ∂ν₀, f z = L (Y z)) :
    AEStronglyMeasurable[(rawInfo W univ).space] Y ν₀ := by
  obtain ⟨ℓ,hℓ⟩ := noise_separator E
  let c (x : E) (i : ℕ) := ℓ i x
  let g := Function.extend c id (fun _ => (0:E))
  have hg : Measurable g := hℓ.measurable_extend measurable_id measurable_const
  have he (x : E) : g (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:E)) x
  choose f hf hv using fun i => h (ℓ i)
  have hm : Measurable[(rawInfo W univ).space] (fun z => g (fun i => f i z)) := by
    letI : MeasurableSpace (ℕ → Ω) := (rawInfo W univ).space
    exact hg.comp (measurable_pi_lambda _ hf)
  refine ⟨_,hm.stronglyMeasurable,?_⟩
  filter_upwards [ae_all_iff.mpr hv] with z hz
  exact ((congrArg g (show (fun i => f i z) = c (Y z) from funext hz)).trans (he _)).symm

theorem local_info (a : Fin n → Channel) (j : RealTorusL2 →ₗᵢ[ℝ] Directions n) :
    AEStronglyMeasurable[(rawInfo W univ).space] (Raw.localField W a j) ν₀ := by
  apply info_by_linear
  intro L
  exact ⟨_,scalar_info W _,(Raw.local_test W a j).linear L⟩

end Raw
end Critical.Tangent.Cylindrical
