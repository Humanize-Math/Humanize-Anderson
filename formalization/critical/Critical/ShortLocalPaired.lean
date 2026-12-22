import Critical.ShortProbeCore
import Critical.ShortLocalTape

/-! The two remaining tests are the cumulant integrals and the
localized comparison with the terminal inverse. The same exceptional
set may be used for all cell bounds of the comparison. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "τ" => (volume : Measure UnitTorus)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (spatialLaw hw : Measure UnitTorus)

local notation "B₀" => cutWeight hw N
local notation "Q₀" => quarter w z
local notation "T₀" => Sides.T Q₀ (B₀)



structure PairedTests (K ρ : ℝ) where
  kernels : y.Anchors hw h₁ z μ₀ K ρ
  E : Set (Ω × ℝ)
  meas : MeasurableSet E
  rare : (μ₀).real E ≤ (N⁻¹)^13
  levels : ∀ᵐ ω ∂μ₀, y.Quiet y' ω → ω ∉ E →
    Nonempty (Block (T₀) ((d₀).R ω) (y'.upper ω) N K)

variable {y y' hw h₁ z} {K ρ K₀ c : ℝ}

private def enlarge {X Y : Type*} [MeasurableSpace X] {m : Measure X}
    {F U : X → ℝ} {proj : X → Y} {a b : ℝ} (h : Anchor m F U a proj) (hab : a ≤ b) :
    Anchor m F U b proj where
  weight := h.weight
  nonneg := h.nonneg
  multiplier := h.multiplier
  positive := h.positive
  localized := h.localized
  integrable := h.integrable
  mass := h.mass.trans hab

theorem PairedTests.core (a : y.PairedTests y' hw h₁ z K₀ ρ) (hk : K₀ ≤ K)
    (h : ∀ ω : Ω × ℝ,
      Rows (Lhs (w := w) y' hw z ω (B₀)) (Rhs b hw z (B₀)) (middleCut N w) N K ∧
      y.Distant hw h₁ z ω (T₀) c ∧
      y.LiftSize hw h₁ z ω K c) :
    Nonempty (y.CoreTests y' hw h₁ z K ρ c) := by
  have hn := b.param.hn
  have he : ShortTest.price N K₀ ≤ ShortTest.price N K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (sq_nonneg _)
  let r := a.kernels
  refine ⟨⟨⟨r.a,r.leading,enlarge r.central he,enlarge r.fourth he,enlarge r.mixed he⟩,
    a.E,a.meas,a.rare,?_⟩⟩
  filter_upwards [a.levels] with ω ho
  intro hq hx
  obtain ⟨t⟩ := ho hq hx
  obtain ⟨h₁,h₂,h₃⟩ := h ω
  exact ⟨⟨{t with budget := t.budget.trans hk}⟩,h₁,h₂,h₃⟩

end Critical.ShortTest.ShortAt
