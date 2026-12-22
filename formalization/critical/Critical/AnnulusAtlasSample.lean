import Critical.AnnulusAtlas

/-! A lossless, square integrable record of an unsmoothed Gaussian channel. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open ContinuousLinearMap


local notation "μ" => (P : Measure Ω)

def scalar (i : ℕ) := (LinearNoise.scalar_two W (axis i)).toLp _

theorem scalar_ae (i : ℕ) :
    ⇑(scalar W i) =ᵐ[μ] W.evaluate (axis i) :=
  (LinearNoise.scalar_two W (axis i)).coeFn_toLp

theorem scalar_norm (i : ℕ) : ‖scalar W i‖ = ‖axis i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,
    ← W.integral_noise_product]
  apply integral_congr_ae
  filter_upwards [scalar_ae W i] with z hz
  rw [hz]
  rfl

def channel (i : ℕ) : Lp RealTorusL2 2 μ :=
  (toSpanSingleton ℝ (basis i)).compLpL 2 μ (scalar W i)

theorem summable_channels : Summable (channel W) := by
  refine Summable.of_norm_bounded (fun i : ℕ => (1/2:ℝ)^i)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  intro i
  refine (((toSpanSingleton ℝ (basis i)).compLpL 2 μ).le_opNorm (scalar W i)).trans
    ((mul_le_mul_of_nonneg_right (norm_compLpL_le _) (norm_nonneg _)).trans_eq ?_)
  rw [norm_toSpanSingleton,basis.orthonormal.norm_eq_one,one_mul,scalar_norm,norm_axis]

def whole : Lp RealTorusL2 2 μ := ∑' i, channel W i
def sample : Ω → RealTorusL2 := whole W

theorem sample_two : MemLp (sample W) 2 μ := Lp.memLp _

theorem sample_meas : Measurable (sample W) := (Lp.stronglyMeasurable _).measurable

theorem coordinate (i j : ℕ) :
    (entry i).compLpL 2 μ (channel W j) = if i=j then scalar W i else 0 := by
  apply Lp.ext
  filter_upwards [(entry i).coeFn_compLpL (channel W j),
    (toSpanSingleton ℝ (basis j)).coeFn_compLpL (scalar W j),Lp.coeFn_zero RealTorusL2 2 μ,
    Lp.coeFn_zero ℝ 2 μ] with z hz hh _ h0
  rw [hz, channel,hh,toSpanSingleton_apply,map_smul,entry,innerSL_apply,
    orthonormal_iff_ite.mp basis.orthonormal]
  split
  · rename_i h
    rw [h,smul_eq_mul,mul_one]
  · rw [smul_zero,h0]
    rfl

theorem measured (i : ℕ) : ∀ᵐ z ∂μ, entry i (sample W z) = W.evaluate (axis i) z := by
  have he : (entry i).compLpL 2 μ (whole W) = scalar W i := by
    rw [whole,((entry i).compLpL 2 μ).map_tsum (summable_channels W)]
    simp only [coordinate]
    rw [tsum_eq_single i (fun j hj => if_neg (Ne.symm hj)),if_pos rfl]
  have hh := (entry i).coeFn_compLpL (whole W)
  rw [he] at hh
  exact hh.symm.trans (scalar_ae W i)

def linear : LinearNoise W (sample W) lift where
  measured := sample_meas W
  code := entry
  embedding := code
  f := axis
  shift := entry_lift
  observed := measured W

end Raw
end Critical.Tangent.Cylindrical

