import Critical.ShortSpatialPoint

/-! The cutoff multiplier on the inverse-weighted test vector gives
exactly the restriction of the original field to a ball of radius N³w. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "τ" => (volume : Measure UnitTorus)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (spatialLaw hw : Measure UnitTorus)

def inputBall (N w : ℝ) := Metric.closedBall (0:UnitTorus) (N^3*w)
def projection (N w : ℝ) := cellProject (inputBall N w) measurableSet_closedBall

theorem projection_norm : ‖projection N w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cellProject_ae (inputBall N w) measurableSet_closedBall f] with x hx
  unfold projection
  by_cases h : x ∈ inputBall N w <;> simp [hx,h]

def weightOperator := torusMultiplication (L := 1)
  (⟨fun x => (weight₁₀ w x:ℂ),Complex.continuous_ofReal.comp (weight_cont hw)⟩ :
    C(UnitTorus,ℂ))

theorem weight_norm : ‖weightOperator hw‖ ≤ 1 := by
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  change ‖(weight₁₀ w x : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos hw x).le]
  exact weight_small hw x

def cutWeight (N : ℝ) := projection N w * weightOperator hw

theorem cutWeight_norm : ‖cutWeight hw N‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul projection_norm (weight_norm hw)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem input_project (ω : Ω × ℝ) :
    cutWeight hw N (y.spatialVector hw h₁ z ω) =
      projection N w (quarter w z ((d₀).V ω (d₀).ψ)) := by
  rw [cutWeight,ContinuousLinearMap.mul_apply]
  apply congrArg (projection N w)
  apply Lp.ext
  have hh : ∀ᵐ x ∂τ, weightOperator hw (y.spatialVector hw h₁ z ω) x =
      (weight₁₀ w x:ℂ)*y.spatialVector hw h₁ z ω x :=
    torusMultiplication_coe ⟨_,Complex.continuous_ofReal.comp (weight_cont hw)⟩ _
  filter_upwards [hh,y.spatial_split hw h₁ z ω] with x hx hy
  exact hx.trans hy.symm

theorem projection_outside (f : UnitTorusL2) :
    ‖f - projection N w f‖^2 = ∫ x in (inputBall N w)ᶜ, ‖f x‖^2 ∂τ := by
  rw [← spatial_sq,← integral_indicator (show MeasurableSet (inputBall N w) from measurableSet_closedBall).compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (projection N w f),
    cellProject_ae (inputBall N w) measurableSet_closedBall f] with x hx he
  rw [hx,Pi.sub_apply,projection,he]
  by_cases h : x ∈ inputBall N w <;> simp [h]

local notation "δ₀" => Real.exp (-(b.β*N))

def InputTail (ω : Ω × ℝ) (K : ℝ) : Prop :=
  Real.sqrt (∫ x in (inputBall N w)ᶜ, ‖y.inputValue hw h₁ z ω x‖^2 ∂τ) ≤ (w/δ₀)^4/K^2

variable {y hw h₁ z} {ω : Ω × ℝ} {K : ℝ}
def InputTail.tail (h : y.InputTail hw h₁ z ω K) :
    y.Tail hw h₁ z ω (cutWeight hw N) (y.spatialVector hw h₁ z ω) K := by
  let f := quarter w z ((y.random hw h₁ z).V ω (y.random hw h₁ z).ψ)
  constructor
  · rw [input_project]
    exact ((projection N w).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      projection_norm)
  · rw [input_project,← Real.sqrt_sq (norm_nonneg (f - projection N w f)),
      projection_outside]
    refine le_trans (le_of_eq (congrArg Real.sqrt (integral_congr_ae ?_))) h
    filter_upwards [ae_restrict_of_ae (y.input_ae hw h₁ z ω)] with x hx
    exact congrArg (fun v : ℂ => ‖v‖^2) hx

end Critical.ShortTest.ShortAt
