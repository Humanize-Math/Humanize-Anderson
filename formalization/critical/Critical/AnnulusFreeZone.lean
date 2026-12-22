import Critical.AnnulusFreeStripe

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellZoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellZoneVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable {κ B ℓ : ℝ} {a : UnitTorus}
local notation "PT" => UnitTorus × UnitTorus
local notation "τ₀" => 1/(n:ℝ)

theorem raw_stripe (T : K) (x : UnitTorus) (i : Cell n) :
    v.raw x T i = ((τ₀)^2)⁻¹ * ∫ p in stripe (τ₀) (tile x i), (v.kernel T p).re ∂π₀ := by
  simp only [raw,scale,stripe_eq]
  rw [integral_indicator (measurable_fst measurableSet_ball)]

theorem missing_stripe (T : K) (x : UnitTorus) (i : Cell n) :
    v.raw x T i - v.cellMean ℓ x T i =
      ((τ₀)^2)⁻¹ * ∫ p in (stripe (τ₀) (tile x i) \ patch (τ₀) ℓ (tile x i)),
        (v.kernel T p).re ∂π₀ := by
  have he : v.cellMean ℓ x T i =
      ((τ₀)^2)⁻¹ * tiles (τ₀) ℓ (fun p => (v.kernel T p).re) (tile x i) := by
    rw [moved_cell, View.cellMean, ←integral_const_mul]
    rfl
  have hi : Integrable (fun p => (v.kernel T p).re) (π₀) :=
    (Complex.continuous_re.comp (v.kernel_cont T)).integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have hs : patch (τ₀) ℓ (tile x i) ⊆ stripe (τ₀) (tile x i) :=
    fun p hp => ⟨hp.1,Set.mem_univ _⟩
  rw [raw_stripe,he,←mul_sub,integral_diff (patch_meas _ _ _) hi.integrableOn hs]
  rfl

variable [NeZero n]

theorem raw_stripe_bound (T : K) (x : UnitTorus) (i : Cell n)
    (hκ : 0 < κ) (hb : 0 ≤ B)
    (hf : ∀ p : PT, dist p.1 (tile x i) < (τ₀)/2 →
      |(v.kernel T p).re| ≤ B/(τ₀)^6 * Real.exp (-κ*(dist p.1 p.2/(τ₀)))) :
    |v.raw x T i| ≤ decayVolume hκ * B := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : (τ₀) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast NeZero.pos n)
  rw [raw_stripe]
  exact stripe_bound hκ (by positivity) hu hb
    (a:=tile x i) (measurableSet_ball.prod MeasurableSet.univ) (Set.Subset.refl _)
    (fun p hp => hf p hp.1)

theorem missing_bound (T : K) (x : UnitTorus) (i : Cell n)
    (hκ : 0 < κ) (hb : 0 ≤ B)
    (hf : ∀ p : PT, dist p.1 (tile x i) < (τ₀)/2 → ℓ*(τ₀) < dist p.1 p.2 →
      |(v.kernel T p).re| ≤ B/(τ₀)^6 * Real.exp (-κ*(dist p.1 p.2/(τ₀)))) :
    |v.cellMean ℓ x T i - v.raw x T i| ≤ decayVolume hκ * B := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : (τ₀) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast NeZero.pos n)
  rw [abs_sub_comm,missing_stripe]
  refine stripe_bound hκ (by positivity) hu hb
    (a:=tile x i) ((measurableSet_ball.prod MeasurableSet.univ).diff (patch_meas _ _ _)) diff_subset ?_
  intro p hp
  exact hf p hp.1.1 (lt_of_not_ge fun h => hp.2 ⟨hp.1.1,h⟩)

end Critical.Tangent.FreeSum.View
