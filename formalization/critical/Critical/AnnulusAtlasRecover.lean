import Critical.AnnulusAtlasApprox

/-! Coordinate recovery from arbitrarily small spatial and level projections. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasRecoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))



namespace Raw


variable {S H : Type} [MeasurableSpace S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure S} [IsProbabilityMeasure μ] (d : Gauss μ H)

include W in
theorem gauss_two (u : H) :
    Integrable (fun z => d.read u z ^ 2) μ ∧ (∫ z, d.read u z ^ 2 ∂μ) = ‖u‖^2 := by
  let m := ‖u‖ • basis 0
  have hm : ‖m‖ = ‖u‖ := by
    rw [show m = ‖u‖ • basis 0 from rfl,norm_smul,basis.orthonormal.norm_eq_one,
      mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  let X := (Gauss.ofWhite W).read m
  have hx : Measurable X := W.measurable_evaluate _
  have he : μ.map (d.read u) = (P : Measure Ω).map X := by
    rw [d.law,show X = (Gauss.ofWhite W).read m from rfl,(Gauss.ofWhite W).law,hm]
  have hf : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have hi : Integrable (fun z => X z^2) (P : Measure Ω) :=
    (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp (LinearNoise.scalar_two W m)
  constructor
  · have hh := (integrable_map_measure hf.aestronglyMeasurable hx.aemeasurable).mpr hi
    rw [← he] at hh
    exact (integrable_map_measure hf.aestronglyMeasurable (d.measurable u).aemeasurable).mp hh
  · rw [← integral_map (d.measurable u).aemeasurable hf.aestronglyMeasurable,
      he,integral_map hx.aemeasurable hf.aestronglyMeasurable]
    change (∫ z, W.evaluate m z^2 ∂(P : Measure Ω)) = _
    simp only [pow_two]
    rw [W.integral_noise_product,real_inner_self_eq_norm_sq,hm,pow_two]

include W in
theorem gauss_diff (u v : H) :
    Integrable (fun z => (d.read u z-d.read v z)^2) μ ∧
      (∫ z, (d.read u z-d.read v z)^2 ∂μ) = ‖u-v‖^2 := by
  have he : (fun z => d.read (u-v) z ^ 2) =ᵐ[μ] fun z => (d.read u z-d.read v z)^2 := by
    filter_upwards [d.linear (u-v) v] with z hz
    rw [sub_add_cancel] at hz
    rw [hz,add_sub_cancel_right]
  obtain ⟨hi,hh⟩ := gauss_two W d (u-v)
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans hh⟩

include W in
theorem compressed_sum (T : RealTorusL2 →L[ℝ] H) (hT : ∀ u, ‖T u‖ ≤ ‖u‖)
    {X : S → RealTorusL2} (hx : ∀ i, ∀ᵐ z ∂μ, entry i (X z) = d.read (T (axis i)) z)
    (u : RealTorusL2) :
    ∀ᵐ z ∂μ, recover u (X z) = d.read (T u) z := by
  let a := selection.choose
  let b (l) := T (partialSum (a l u) u)
  let F (l : ℕ) (z : S) := ENNReal.ofReal ((d.read (b l) z - d.read (T u) z)^2)
  have mf (l) : Measurable (F l) :=
    (((d.measurable _).sub (d.measurable _)).pow_const 2).ennreal_ofReal
  have hf (l : ℕ) : (∫⁻ z, F l z ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^l) := by
    obtain ⟨hi,he⟩ := gauss_diff W d (b l) (T u)
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),he]
    apply ENNReal.ofReal_le_ofReal
    unfold b
    rw [← map_sub]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((hT _).trans (selection.choose_spec.2 l u)) 2).trans ?_
    exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by decide)
  have ht : (∫⁻ z, ∑' l, F l z ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun l => (mf l).aemeasurable)]
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hf).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have hu (l) : ∀ᵐ z ∂μ, recoverSum (a l u) u (X z) = d.read (b l) z := by
    filter_upwards [ae_all_iff.mpr hx,d.finite_sum (Finset.range (a l u))
      (fun i => coefficient i u) (fun i => T (axis i))] with z hz hs
    simp only [b,partialSum,map_sum,map_smul,hs,recoverSum,hz]
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum mf) ht,ae_all_iff.mpr hu] with z hz he
  have hs : Summable (fun n => (d.read (b n) z - d.read (T u) z)^2) := by
    simpa only [F, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (f := fun n => F n z) hz.ne
  have h := hs.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  have hh : Tendsto (fun n => recoverSum (a n u) u (X z)) atTop (𝓝 (d.read (T u) z)) := by
    simp only [he]
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using h)
  exact hh.limUnder_eq

end Raw
end Critical.Tangent.Cylindrical

