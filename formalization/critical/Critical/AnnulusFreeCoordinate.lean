import Critical.AnnulusFreeBiasRows
import Critical.AnnulusFreeQuadMeasure

/-! The two sites of the annular motion are homogeneous in the
transported perturbation. Pairing with a cell functional separates
the perturbation of the field and the action of the local derivative. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass InnerProductSpace
local instance whirlColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlColumnVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n L : ℕ} [NeZero n] {N θ ℓ : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "K" => UnitTorusOperator

omit [NeZero n] in
theorem whirl_scale (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E) (d₀ c : ℝ) (z : Ω) :
    whirl hm (fun i z => c * Y i z) Z h (fun i z => c • P i z) d₀ z =
      c • whirl hm Y Z h P d₀ z := by
  unfold whirl
  rw [smul_comm c]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm c,smul_sub c,smul_comm c,mul_smul]

omit [NeZero n] in
theorem View.cellMean_add (v : View n N θ) (ℓ : ℝ) (x : UnitTorus)
    (T G : K) (i : Cell n) :
    v.cellMean ℓ x (T+G) i = v.cellMean ℓ x T i + v.cellMean ℓ x G i := by
  have hi (F : K) : IntegrableOn (v.localValue x F i) (patch (1/(n:ℝ)) ℓ 0) (π₀) :=
    ((v.localValue_cont x F i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  unfold View.cellMean
  rw [← integral_add (hi T) (hi G)]
  apply integral_congr_ae
  filter_upwards with a
  simp only [View.localValue,View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    inner_add_right,Complex.add_re,mul_add]

variable [MeasurableSpace Ω] {μ ν : Measure Ω}
    {v : View n N θ} {F G : Ω → UnitTorusOperator} {ε η d₀ : ℝ}
    {b : Response ν n E} {Z : Cell n → Ω → ℝ}

theorem Response.both (hm : 4*L ≤ n)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (y : S)
    (ha : ∀ i, Bill μ (fun z => v.cellMean ℓ x (F z) i - b.Y i z) ε)
    (hb : ∀ i, Bill μ (fun z => v.cellMean ℓ x (G z) i -
      b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) η) :
    Bill μ (fun z => (∑ i, v.coeff x y i * v.cellMean ℓ x (F z + G z) i) -
      reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀ z)
      (v.envelope * (ε+η)) := by
  simp only [View.cellMean_add,reads,← Finset.sum_sub_distrib,← mul_sub]
  refine weighted_bill _ _ (v.coeff_absolute x y) (add_nonneg hε hη) ?_
  intro i
  simp only [add_sub_add_comm]
  exact (ha i).add (hb i)

end Critical.Tangent.FreeSum
