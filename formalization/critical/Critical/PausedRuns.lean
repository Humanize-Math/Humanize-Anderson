import Critical.TransitPausedTests
import Critical.SlotHeatRuns
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pausedRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def PausedRunsWith (B κ Kₚ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > (0:ℝ), θ ≤ 1/5000000000 ∧ ∃ M > 0, ∃ d₀ > 0, ∃ F ≥ 0,
        ∀ n : ℕ, 0 < n → ∀ χ > (0:ℝ), ∃ (r D f : ℕ), 1 ≤ f ∧
          f+2+2*(4*n)+3 ≤ D ∧ Gauge.Board.pdepth θ (f+2+2*(4*n)) ≤ r ∧
          ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterPausedTests W φ m B J R N C θ M hu r D f n χ Kₚ d₀ F K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)


open Alarm.Selection
variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem PausedRunsWith.slot {hu : d.s.β ≤ 1/100000000} {H Kₚ : ℝ}
    (h : PausedRunsWith φ W d s m B κ Kₚ hu finish)
    (hc : Calibrated φ W d s m B H) (hclip : Alarm.OffBall.Clipping W φ (2*H) B)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B) (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hslot : Alarm.OffBall.Clipping W φ
      (64*(Gauge.Board.plateDepth (Gauge.Board.frozenExponent s m.H Kₚ)).val) B)
    (hjets : CommonDecision W φ m B)
    (hwidth : Gauge.slotWidth W φ m B Kₚ ≤ m.C)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 Kₚ)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    SlotRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hw : Alarm.OffBall.Clipping W φ ((Gauge.crudePrice m + 2)+10) B := by
    obtain ⟨T,ht'⟩ := hclip
    have hu' := Gauge.historyExponent_nonneg m
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price,Gauge.crudePrice_history m,hu'])
        i.length_pos.le))⟩
  have hb' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price]) i.length_pos.le))⟩

  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hcal := paused_to_slot W φ m hB Kₚ hwidth hloc g h₁ hw hb' hslot hT hh hc.gap.le hu
    h₃ hc.basis.normalized hjets
  refine (h.and_eventually (hcov.and hcal)).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,hcov,hcal⟩
  refine ⟨h₁,(h₂.and_eventually (hcov.and hcal)).mono ?_⟩
  rintro J ⟨hJ,hcov,⟨n,hn,χ,hχ,hcal⟩⟩ Kₓ δ₀ hδ₀
  obtain ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,c₁,hc₁,F,hF,hb⟩,hs⟩ :=
    hJ Kₓ δ₀ hδ₀
  refine ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',
    ⟨θ,ht,hθ,M,hM,c₁,hc₁,F,hF,?_⟩,hs⟩
  obtain ⟨r,D,f,hf,hD,hr₀,hc₀⟩ := hb n hn χ hχ
  intro q₀ _
  obtain ⟨q₁,hq⟩ := exists_nat_gt (2/θ)
  refine ⟨q₁,by rw [mul_comm];exact ((div_lt_iff₀ ht).mp hq).le,?_⟩
  intro K₁ K₂ K₃
  filter_upwards [hc₀ K₁ K₂ K₃,hcov,hcal r D f q₀ q₁ hf θ M hD hr₀] with N hN hcov hfun
  exact hfun hcov hN

end Critical.Trajectory.Chart

