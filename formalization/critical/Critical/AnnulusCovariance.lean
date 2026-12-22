import Critical.AnnulusGaussian

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularCovFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


namespace LinearNoise

theorem scalar_two (W : WhiteNoiseLaw ξ P) (m : Lp ℝ 2 ξ) :
    MemLp (W.evaluate m) 2 P := by
  apply (memLp_two_iff_integrable_sq (W.measurable_evaluate m).aestronglyMeasurable).mpr
  simpa only [Nat.mul_one,sq_abs] using W.integrable_even_abs m 1

variable [CompleteSpace E]
    (b : LinearNoise W X J) (hi : MemLp X 2 P)

include b in
theorem integrate {Y : Ω → ℝ} (hy : MemLp Y 2 P) (hi : MemLp X 2 P)
    (m : Lp ℝ 2 ξ) (hm : ∀ i, ∫ z, Y z * W.evaluate (b.f i) z ∂P = ⟪m,b.f i⟫_ℝ) :
    (∫ z, Y z • X z ∂P) = J m := by
  have hh : Integrable (fun z => Y z • X z) P := memLp_one_iff_integrable.mp (hi.smul hy)
  apply b.embedding.injective
  funext i
  dsimp only
  rw [b.shift,← (b.code i).integral_comp_comm hh,← hm i]
  apply integral_congr_ae
  filter_upwards [b.observed i] with z hz
  rw [map_smul,hz,smul_eq_mul]

include b hi in
theorem covariance (m : Lp ℝ 2 ξ) :
    (∫ z, W.evaluate m z • X z ∂P) = J m :=
  b.integrate (scalar_two W m) hi m (fun i => W.integral_noise_product m (b.f i))

include b hi in
theorem projection (ℓ : E →L[ℝ] ℝ) (m : Lp ℝ 2 ξ) :
    (∫ z, W.evaluate m z * ℓ (X z) ∂P) = ⟪m,(ℓ.comp J).adjoint 1⟫_ℝ := by
  have hh : Integrable (fun z => W.evaluate m z • X z) P :=
    memLp_one_iff_integrable.mp (hi.smul (scalar_two W m))
  have he := congrArg ℓ (b.covariance hi m)
  rw [← ℓ.integral_comp_comm hh] at he
  simpa only [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply,
    RCLike.inner_apply,conj_trivial,one_mul,mul_one,map_smul,smul_eq_mul] using he

include b hi in
theorem functional (ℓ : E →L[ℝ] ℝ) :
    ∀ᵐ z ∂P, W.evaluate ((ℓ.comp J).adjoint 1) z = ℓ (X z) := by
  let m := (ℓ.comp J).adjoint 1
  let Y z := ℓ (X z) - W.evaluate m z
  have hu : MemLp (fun z => ℓ (X z)) 2 P := hi.of_le_mul
    (ℓ.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (.of_forall fun z => ℓ.le_opNorm _)
  have hy : MemLp Y 2 P := hu.sub (scalar_two W m)
  have ho : ∀ v, ∫ z, Y z * W.evaluate v z ∂P = 0 := by
    intro v
    simp only [Y,mul_comm _ (W.evaluate v _),mul_sub]
    rw [integral_sub (f:=fun z => W.evaluate v z * ℓ (X z)) (g:=fun z => W.evaluate v z * W.evaluate m z) ((scalar_two W v).integrable_mul hu)
      ((scalar_two W v).integrable_mul (scalar_two W m)),b.projection hi ℓ v,
      W.integral_noise_product,sub_self]
  have he : (∫ z, Y z • X z ∂P) = 0 :=
    (b.integrate hy hi 0 (fun i => by rw [ho,inner_zero_left])).trans (map_zero J)
  have hh : Integrable (fun z => Y z • X z) P := memLp_one_iff_integrable.mp (hi.smul hy)
  have hz : (∫ z, Y z * ℓ (X z) ∂P) = 0 := by
    have hh' := congrArg ℓ he
    rw [← ℓ.integral_comp_comm hh] at hh'
    simpa only [map_smul,smul_eq_mul,map_zero] using hh'
  have he' : (∫ z, Y z * Y z ∂P) = 0 := by
    change (∫ z, Y z * (ℓ (X z) - W.evaluate m z) ∂P) = 0
    simp only [mul_sub]
    rw [integral_sub (f:=fun z => Y z * ℓ (X z)) (g:=fun z => Y z * W.evaluate m z) (hy.integrable_mul hu) (hy.integrable_mul (scalar_two W m)),
      hz,ho,sub_zero]
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => mul_self_nonneg (Y z)) (hy.integrable_mul hy)).mp he'
  filter_upwards [ha] with z h
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp h)).symm

end LinearNoise
end Critical.Tangent.Cylindrical
