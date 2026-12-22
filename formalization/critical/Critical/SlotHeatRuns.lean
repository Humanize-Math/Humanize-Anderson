import Critical.TransitSlotTests
import Critical.ScoreFocused
import Critical.TangentThermalPresound
import Critical.DirectionRuns
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance slotRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def SlotRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > (0:ℝ), θ ≤ 1/5000000000 ∧ ∃ M > 0, ∃ d₀ > 0, ∃ F ≥ 0,
        ∀ n : ℕ, 0 < n → ∃ r : ℕ, 2 ≤ θ*r ∧ ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterSlotTests W φ m B J R N C θ M hu n r d₀ F K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)


open Alarm.Selection
variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem SlotRunsWith.direction {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : SlotRunsWith φ W d s m B κ hu finish)
    (hc : Calibrated φ W d s m B H) (hclip : Alarm.OffBall.Clipping W φ (2*H) B)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B) (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hdeep : Alarm.OffBall.Clipping W φ (128*H) B)
    (hjets : Gauge.Board.DecisionJets W φ m B) (hwidth : Gauge.Board.SensorLayout W φ m B)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    DirectionRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hact := Gauge.Board.pulse_activity W φ m hB g hT hh hc.gap.le hu h₃
  have hroom := Gauge.Board.sound_room W φ m hB g hc.price hclip hT hh hc.gap.le hu h₃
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
  have hplate := Gauge.Board.plate_prices W φ m hB g hc.price hdeep hT hh hc.gap.le hu h₃ hjets hwidth
  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hcal := Gauge.Board.calibrated_all W φ m hB g h₁ hw hb' hT hh hc.gap.le hu h₃
  refine (h.and_eventually (hact.and (hroom.and (hcov.and (hcal.and hplate))))).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,ha,hrm,hcov,hcal,hplate⟩
  refine ⟨h₁,(h₂.and_eventually (ha.and (hrm.and (hcov.and (hcal.and hplate))))).mono ?_⟩
  rintro J ⟨hJ,hp,⟨n,hn,hv⟩,hcov,hcal,hplate⟩ Kₓ δ₀ hδ₀
  obtain ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,c₁,hc₁,F,hF,hb⟩,hs⟩ :=
    hJ Kₓ δ₀ hδ₀
  refine ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',
    ⟨θ,ht,by linarith only [hθ],M,hM,c₁,hc₁,F,hF,?_⟩,hs⟩
  obtain ⟨r,hr₀,hc₀⟩ := hb n hn
  intro K₁ K₂ K₃
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hp.and ((hv r).and hplate))
  filter_upwards [hc₀ K₁ K₂ K₃,Gauge.Board.strip_prices W φ m B J C hc.basis.normalized (by linarith only [hh]) n r,
    eventually_ge_atTop A₀,hcov,hcal,Gauge.Board.slot_prices W φ m B hc.basis.normalized hh n r θ M,
    Gauge.Board.hot_prices W φ m hB g.profiles n r θ M]
    with N hN hD' hL hf hg hslt hw
  exact slot_to_direction hθ hr₀ hD' hslt hw
    (fun d _ ha hl he hp hy hq _ hk => hg hf d ha hl he hp hy hq hk) (by
      intro A hA θ M s w d hp hthrough
      obtain ⟨hp₁,hp₂,hp₃⟩ := h₀ A (hL.trans hA)
      exact ⟨hp₁ d hp hthrough,hp₂ d hp hthrough,hp₃ d hp hthrough⟩) hN

end Critical.Trajectory.Chart
