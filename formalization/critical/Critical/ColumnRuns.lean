import Critical.TransitColumnTests
import Critical.DirectionRuns
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance columnRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {κ : ℝ}

/-- The same large scales and measuring rules must realize the trajectory and the
last comparison. Keeping that comparison as a parameter permits a new rule for fixing
the terminal radius without changing the earlier tests. -/
def ColumnRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/5000000000 ∧ ∃ M > 0, ∃ d₀ > 0, ∃ F ≥ 0,
        ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterColumnTests W φ m B J R N C θ M hu d₀ F K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)


open Alarm.Selection
variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem ColumnRunsWith.direction {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : ColumnRunsWith φ W d s m B κ hu finish)
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    DirectionRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hact := Gauge.Board.pulse_activity W φ m hB g hT hh hc.gap.le hu h₃
  refine (h.and_eventually hact).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,ha⟩
  refine ⟨h₁,(h₂.and_eventually ha).mono ?_⟩
  rintro J ⟨hJ,hp⟩ Kₓ δ₀ hδ₀
  obtain ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,c₁,hc₁,F,hF,hb⟩,hs⟩ :=
    hJ Kₓ δ₀ hδ₀
  refine ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',
    ⟨θ,ht,by linarith only [hθ],M,hM,c₁,hc₁,F,hF,?_⟩,hs⟩
  intro K₁ K₂ K₃
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp hp
  filter_upwards [hb K₁ K₂ K₃,Gauge.Board.column_prices W φ m B J C hc.basis.normalized (by linarith only [hh]),
    eventually_ge_atTop A₀] with N hN hD' hL
  exact column_to_direction hθ hD' (by
    intro A hA θ M s w d hp hv
    exact h₀ A (hL.trans hA) d hp hv) hN

end Critical.Trajectory.Chart
