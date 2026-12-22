import Critical.AnnulusFreeGlide

/-! Local comparison on a spatial patch. The normalization by the patch
volume is retained before averaging each scalar coefficient. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlSlicesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlSlicesVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {N θ ℓ ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)
local notation "K" => UnitTorusOperator

structure Slices (μ : Measure Ω) (v : View n N θ) (x : UnitTorus) (ℓ ε : ℝ)
    (F : Ω → K) (Y : S → Cell n → Ω → ℝ) (Z : Cell n → Ω → ℝ) : Prop where
  measured : ∀ i, Measurable (fun p : (S) × Ω => v.localValue x (F p.2) i p.1)
  joint : ∀ i, Measurable (fun p : (S) × Ω => Y p.1 i p.2)
  integrable : ∀ i z, IntegrableOn (fun t => Y t i z) (patch (1/(n:ℝ)) ℓ 0) (π₀)
  mean : ∀ i z, (∫ t in patch (1/(n:ℝ)) ℓ 0, Y t i z ∂π₀) = Z i z
  point : ∀ t ∈ patch (1/(n:ℝ)) ℓ 0, ∀ i, Bill μ (fun z =>
    (π₀).real (patch (1/(n:ℝ)) ℓ 0) * (v.localValue x (F z) i t - Y t i z)) (ε/2)

variable {v : View n N θ} {F G : Ω → K}
  {Y Y' : S → Cell n → Ω → ℝ} {Z Z' : Cell n → Ω → ℝ}

theorem Slices.cost [SFinite μ] (a : Slices μ v x ℓ ε F Y Z)
    (he : 0 ≤ ε) (i : Cell n) :
    Bill μ (fun z => v.cellMean ℓ x (F z) i - Z i z) ε := by
  let X (t : S) (z : Ω) := v.localValue x (F z) i t - Y t i z
  have hh : (fun z => v.cellMean ℓ x (F z) i - Z i z) =
      fun z => ∫ t in U, X t z ∂π₀ := by
    funext z
    unfold X
    rw [integral_sub _ (a.integrable i z),a.mean]
    · rfl
    exact ((v.localValue_cont x (F z) i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [hh]
  exact ((average_scaled (Y:=X) (patch_meas _ _ _)
    ((a.measured i).sub (a.joint i)) (by linarith : 0 ≤ ε/2)
    (fun t h => a.point t h i))).mono (by linarith)

theorem View.localValue_add (v : View n N θ) (x : UnitTorus) (F G : K)
    (i : Cell n) (t : S) :
    v.localValue x (F+G) i t = v.localValue x F i t + v.localValue x G i t := by
  simp only [View.localValue,View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    inner_add_right,Complex.add_re,mul_add]

theorem Slices.pair (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z')
    {t : S} (ht : t ∈ U) (i : Cell n) :
    Bill μ (fun z => (λ₀) * (v.localValue x (F z + G z) i t - (Y t i z + Y' t i z))) ε := by
  simp_rw [View.localValue_add,add_sub_add_comm,mul_add]
  exact ((a.point t ht i).add (b.point t ht i)).mono (by linarith)

theorem View.shifted_continuous (v : View n N θ) (x : UnitTorus) (y : S) (i : Cell n) :
    Continuous (fun t => v.shifted x y t i - v.coeff x y i) := by
  simp_rw [View.shifted_value]
  exact (continuous_const.mul (Complex.continuous_re.comp
    ((v.window_cont y).comp (continuous_id.add continuous_const)))).sub continuous_const

theorem Slices.displaced (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z')
    (y : S) : Measurable (fun p : (S) × Ω => ∑ i,
      v.displacementError x y (F p.2 + G p.2) i p.1) := by
  apply Finset.measurable_sum
  intro i _
  simp only [View.displacementError,View.localValue_add]
  exact ((v.shifted_continuous x y i).measurable.comp measurable_fst).mul
    ((a.measured i).add (b.measured i))

theorem Slices.changed (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z')
    (y : S) : Measurable (fun p : (S) × Ω =>
        ∑ i, (v.shifted x y p.1 i - v.coeff x y i) * (Y p.1 i p.2 + Y' p.1 i p.2)) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((v.shifted_continuous x y i).measurable.comp measurable_fst).mul ((a.joint i).add (b.joint i))

theorem Slices.change_integrable (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z')
    (y : S) (z : Ω) : IntegrableOn (fun t =>
        ∑ i, (v.shifted x y t i - v.coeff x y i) * (Y t i z + Y' t i z)) (U) (π₀) := by
  refine integrable_finset_sum _ (fun i _ => ?_)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (v.shifted_continuous x y i).continuousOn
  exact ((a.integrable i z).add (b.integrable i z)).bdd_mul
    (v.shifted_continuous x y i).aestronglyMeasurable ⟨C,fun x => hC x (Set.mem_univ _)⟩

theorem Slices.measured_mean (a : Slices μ v x ℓ ε F Y Z) (i : Cell n) :
    Measurable (Z i) := by
  rw [← funext (a.mean i)]
  exact (a.joint i).stronglyMeasurable.integral_prod_left.measurable

end Critical.Tangent.FreeSum
