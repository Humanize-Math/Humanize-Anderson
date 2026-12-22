import Critical.AnnulusFreeTwinMask
import Critical.AnnulusFreeRecenter



noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellSampleDropFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellSampleDropVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]


local notation "t₀" => 1/(n:ℝ)
local notation "E₀" => α × α


theorem mean_drop {M g : ℝ} (hn : 1 ≤ N) (hg : 0 ≤ g)
    (hu : testCost (M*Real.log N) ≤ N)
    (x : UnitTorus) (i : Cell n) (T U : K)
    (h : ∀ p ∈ patch (t₀) (M*Real.log N) 0,
      |(v.kernel (T-U) (baseAt x i p)).re| ≤ g/N^11/(t₀)^6) :
    |v.cellMean (M*Real.log N) x T i - v.cellMean (M*Real.log N) x U i| ≤ g/N^10 := by
  let ℓ := M*Real.log N
  have ht := zero_lt_one.trans_le hn
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [←v.cellMean_sub,←Real.norm_eq_abs,cellMean]
  have hb (p : α × α) (h₁ : p ∈ patch (t₀) ℓ 0) : ‖v.localValue x (T-U) i p‖ ≤
      ((t₀)^2)⁻¹*(g/N^11/(t₀)^6) := by
    rw [localValue,norm_mul,Real.norm_of_nonneg (show 0 ≤ ((t₀)^2)⁻¹ by positivity),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h p h₁) (by positivity)
  have he := (window_mass (n:=n) ℓ).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  refine (norm_setIntegral_le_of_norm_le_const
    (μ:=π₀) (measure_lt_top _ (patch (t₀) ℓ 0)) hb).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  field_simp
  ring

theorem point_drop {M g : ℝ} (hn : 1 ≤ N) (hg : 0 ≤ g)
    (hu : testCost (M*Real.log N) ≤ N)
    (x : UnitTorus) (i : Cell n) (T U : K)
    (h : ∀ p ∈ patch (t₀) (M*Real.log N) 0,
      |(v.kernel (T-U) (baseAt x i p)).re| ≤ g/N^11/(t₀)^6)
    {p : α × α} (hp : p ∈ closure (patch (t₀) (M*Real.log N) 0)) :
    |v.pointForm (M*Real.log N) x i p T - v.pointForm (M*Real.log N) x i p U| ≤ g/N^10 := by
  have ht := zero_lt_one.trans_le hn
  rw [←map_sub]
  have hh : Continuous (fun p => (v.kernel (T-U) (baseAt x i p)).re) :=
    Complex.continuous_re.comp ((v.kernel_cont _).comp (continuous_id.add continuous_const))
  have hs : |(v.kernel (T-U) (baseAt x i p)).re| ≤ g/N^11/(t₀)^6 :=
    closure_minimal (fun q hq => h q hq) (isClosed_le hh.abs continuous_const) hp
  refine (v.pointForm_le _ _ _ _ _ (by positivity) hs).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.FreeSum.View
