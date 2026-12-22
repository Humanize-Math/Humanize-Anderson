import Critical.ShortSpatialVector

/-! Only an upper estimate for the actual tenth moment is needed.
Its finiteness at each fixed cutoff follows from the operator bound. -/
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

theorem scalar_tenth (x : UnitTorus) :
    Integrable (fun ω => y.scalarSample hw h₁ z (ω,x)^10) μ₀ := by
  obtain ⟨C,hC,hb⟩ := y.V_bound hw h₁ z
  let M := Real.sqrt (squareMass w) *
    ((‖sensor hw z x‖ * (C * ‖(d₀).ψ‖)) / weight₁₀ w x) / (weight₁₀ w x * b.p.g)
  have hm : Measurable (fun ω => y.scalarSample hw h₁ z (ω,x)) :=
    (y.scalar_meas hw h₁ z).comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (M^10)).mono' (hm.pow_const 10).aestronglyMeasurable ?_
  filter_upwards with ω
  have ht := weight_pos hw x
  have hg := b.p.g_positive
  unfold scalarSample liftedInput inputValue
  rw [norm_pow,Real.norm_of_nonneg (by positivity),norm_div,Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ ht.le) (Real.sqrt_nonneg _)) (mul_nonneg ht.le hg.le)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((((d₀).V ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _)))
    (norm_nonneg _))

structure Tenth (K : ℝ) where
  L : ℝ
  estimate : ∀ᵐ x ∂ν₀, (∫ ω, y.scalarSample hw h₁ z (ω,x)^10 ∂μ₀) ≤ L*N^(1/100:ℝ)
  budget : ShortTest.multiplier^5*(1+L) ≤ K

variable {y hw h₁ z} {K : ℝ}

def Tenth.point (h : y.Tenth hw h₁ z K) : PointInput μ₀ ν₀ N K :=
  ⟨y.scalarSample hw h₁ z,y.scalar_meas hw h₁ z,h.L,
    h.estimate.mono fun x hx => ⟨y.scalar_tenth hw h₁ z x,hx⟩,h.budget⟩

def Tenth.vector (h : y.Tenth hw h₁ z K) (ω : Ω × ℝ) :
    y.Vector hw h₁ z ω (h.point.size ω) := by
  refine ⟨y.spatialVector hw h₁ z ω,weight₁₀ w,
    (weight_cont hw).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    weight_l2 hw,?_,(y.spatial_size hw h₁ z ω).le⟩
  filter_upwards [y.spatial_split hw h₁ z ω] with x hx
  rw [hx,norm_mul,Complex.norm_real]

end Critical.ShortTest.ShortAt
