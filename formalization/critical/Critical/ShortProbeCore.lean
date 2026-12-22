import Critical.ShortProbeBundle
import Critical.ShortRunCover

/-! The local estimates still needed after the unconditional moment and
middle kernel tests. One exceptional event suffices for all of them. -/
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


structure OuterRegion (ω : Ω × ℝ) (K c : ℝ) : Prop where
  levels : Nonempty (Block (T₀) ((d₀).R ω) (y'.upper ω) N K)
  exterior : Rows (Lhs (w := w) y' hw z ω (B₀)) (Rhs b hw z (B₀)) (middleCut N w) N K
  distant : y.Distant hw h₁ z ω (T₀) c
  lift : y.LiftSize hw h₁ z ω K c


structure CoreTests (K ρ c : ℝ) where
  kernels : y.Anchors hw h₁ z μ₀ K ρ
  E : Set (Ω × ℝ)
  meas : MeasurableSet E
  rare : (μ₀).real E ≤ (N⁻¹)^13
  localize : ∀ᵐ ω ∂μ₀, y.Quiet y' ω → ω ∉ E → y.OuterRegion y' hw h₁ z ω K c

variable {y y' hw h₁ z} {K ρ c : ℝ}

def coreScale (hK : 0 ≤ K) (hρ : 0 < ρ) (hc : 0 < c) : BoxScale :=
  ⟨K,ρ,c,0,2,260,hK,hρ,hc,le_rfl,by norm_num,by norm_num⟩

private theorem indicator (E : Set (Ω × ℝ)) (he : MeasurableSet E) :
    let F := E.indicator (fun _ => (1:ℝ))
    Measurable F ∧ Integrable (fun ω => |F ω|^260) μ₀ ∧
    (∫ ω, |F ω|^260 ∂μ₀) = (μ₀).real E := by
  intro F
  have hh : (fun ω => |F ω|^260) = F := by
    funext ω
    by_cases h : ω ∈ E <;> simp [F,h]
  rw [hh]
  refine ⟨measurable_const.indicator he,(integrable_const _).indicator he,?_⟩
  unfold F
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]

theorem CoreTests.box (b₀ : y.CoreTests y' hw h₁ z K ρ c) (u : y.ProbeTests hw h₁ z K c 13)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hc : 0 < c) :
    Nonempty (y.BoxTests y' hw h₁ z (coreScale hK hρ hc)) := by
  let E := b₀.E ∪ u.E
  have he := b₀.meas.union u.meas
  obtain ⟨hm,hi,hh⟩ := indicator (P := P) E he
  refine ⟨⟨1,by simp [coreScale],fun _ => E.indicator (fun _ => (1:ℝ)),
    fun _ => hm,fun _ => hi,?_,b₀.kernels,u.tenth,?_⟩⟩
  · intro i
    change (∫ ω, |E.indicator (fun _ => (1:ℝ)) ω|^260 ∂μ₀) ≤
      2 * N^(-((260:ℕ):ℝ)/20)
    rw [hh,show -((260:ℕ):ℝ)/20 = -((13:ℕ):ℝ) by norm_num,
      Real.rpow_neg (zero_le_one.trans b.param.hn),Real.rpow_natCast,← inv_pow,two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add b₀.rare u.rare)
  filter_upwards [b₀.localize] with ω ho
  intro hq hx
  have hω : ω ∉ E := by
    intro ht
    have := hx 0
    simp [ht] at this
  have hω₁ : ω ∉ b₀.E := fun h => hω (.inl h)
  have hω₂ : ω ∉ u.E := fun h => hω (.inr h)
  have h := ho hq hω₁
  exact ⟨h.levels,u.field ω hω₂,h.exterior,h.distant,u.input ω hω₂,h.lift⟩

end Critical.ShortTest.ShortAt
