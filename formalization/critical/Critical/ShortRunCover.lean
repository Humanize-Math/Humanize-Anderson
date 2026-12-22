import Critical.ShortSpatialRegion

/-! Add the one measurable exceptional set for the whole mask
history to the polynomial family of short tests. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout Shield.Alarm Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))


structure BoxScale where
  K : ℝ
  ρ : ℝ
  c : ℝ
  A : ℝ
  C : ℝ
  p : ℕ
  bound : 0 ≤ K
  signal : 0 < ρ
  rate : 0 < c
  power : 0 ≤ A
  nonneg : 0 ≤ C
  high : A+12 < (p:ℝ)/20

def BoxScale.Budget (v : BoxScale) (β N : ℝ) :=
  N^v.A * (Real.exp (-(β/2)*N) + v.C*N^(-(v.p:ℝ)/20)) ≤ (N⁻¹)^12

theorem BoxScale.eventual (v : BoxScale) {β : ℝ} (hb : 0 < β) :
    ∀ᶠ N in atTop, v.Budget β N := Cover.eventual_price v.A v.C (half_pos hb) v.high

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (v : BoxScale)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))

structure BoxTests where
  n : ℕ
  count : (n:ℝ) ≤ N^v.A
  X : Fin n → Ω × ℝ → ℝ
  measurable : ∀ i, Measurable (X i)
  integrable : ∀ i, Integrable (fun ω => |X i ω|^v.p) μ₀
  moment : ∀ i, (∫ ω, |X i ω|^v.p ∂μ₀) ≤ v.C*N^(-(v.p:ℝ)/20)
  kernels : y.Anchors hw h₁ z μ₀ v.K v.ρ
  tenth : y.Tenth hw h₁ z v.K
  localize : ∀ᵐ ω ∂μ₀, y.Quiet y' ω → (∀ i, |X i ω| < 1) → y.Region y' hw h₁ z ω v.K v.c

variable {y y' hw h₁ z v}

theorem BoxTests.expansion (h : y.BoxTests y' hw h₁ z v) (hq : y.MostlyQuiet y')
    (hc : v.Budget b.β N) (hk : Enough b.layers.δ v.K)
    (hreal : y.RealField) (hl : Real.exp (-N) ≤ w)
    (hp : Payment (b.layers.k:ℝ) b.layers.B b.layers.δ v.K v.c N)
    (hs : ShiftLayers b) (l : Loss)
    (hn : (b.layers.k:ℝ) ≤ l.K*N)
    (ht : ∀ i < b.layers.k, ∀ t ∈ Set.Icc (0:ℝ) 1,
      l.Local (PositiveEnd.sigma b) b.β N (b.layers.layer i).t
        (traceMean μ₀ (((b.layers.layer i).layer μ₀).level.Y N))
        (siteMean μ₀ (b.layers.inverse (PositiveEnd.sigma b) i)) t) :
    Nonempty (ExpansionData b hw h₁ z l b.layers.δ b.layers.B v.K v.ρ) := by
  obtain ⟨E,he,hr,hq⟩ := hq
  have hd : ((1:ℕ):ℝ) ≤ N^v.A := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow b.param.hn v.power
  let g : Cover μ₀ N := ⟨v.A,b.β/2,v.C,v.p,v.nonneg,1,h.n,hd,h.count,fun _ => E,h.X,
    fun _ => he,h.measurable,fun _ => hr,h.integrable,h.moment,hc⟩
  refine ⟨⟨y,y',hs,rfl,rfl,hn,ht,g,h.kernels.tests hreal,hk,spatialLaw hw,h.tenth.point,?_⟩⟩
  filter_upwards [h.localize] with ω ho
  refine ⟨h.tenth.vector ω,fun hw' => ?_⟩
  obtain ⟨ha,hb⟩ := g.good hw'
  have hu := hq ω (ha 0)
  have hv : 0 < v.K := by linarith only [hk.large]
  exact ((ho hu hb).bounds hu hp hl v.rate hv).local_bounds hu hk hp.changes

end Critical.ShortTest.ShortAt
