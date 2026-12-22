import Critical.TestedPulses
import Critical.AdaptiveSensorEstimates
import Critical.PathTestedMotion

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance slotInputsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Analytic tests at the fixed and varying cutoffs. The parameters of
the subsequent velocity construction do not enter these estimates. -/
def SlotInputs (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∃ᶠ C in atTop, ∃ θ > (0:ℝ), θ ≤ 1/5000000000 ∧ ∃ M > 0, ∃ c > 0, ∃ F ≥ 0,
      ∀ n : ℕ, 0 < n → ∃ r : ℕ, 2 ≤ θ*r ∧ ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
        OuterSlotTests W φ m B J R N C θ M hu n r c F K₁ K₂ K₃

variable {φ W d s m}

theorem SlotInputs.rules {κ : ℝ} {hu : d.s.β ≤ 1/100000000}
    (h : SlotInputs φ W d s m B κ hu) :
    SlotRunsWith φ W d s m B κ hu (fun _ _ _ => True) := by
  refine h.mono ?_
  rintro R ⟨hb,hr⟩
  refine ⟨hb,hr.mono ?_⟩
  intro J hj K₀ δ₀ hδ
  obtain ⟨C,hC,hK⟩ := (hj.and_eventually (eventually_ge_atTop K₀)).exists
  let K := max 1280 (max (184*(1+C)*64) K₀)
  let δ := min ((1:ℝ)/400) δ₀
  let c := min (d.s.β/240) δ₀
  have hk : 1280 ≤ K := le_max_left _ _
  have hd : 0 < δ := lt_min (by norm_num) hδ
  have hc : 0 < c := lt_min (div_pos s.beta (by norm_num)) hδ
  exact ⟨C,K,δ,c,hk,hd,hc,hK,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),min_le_left _ _,min_le_right _ _,
    min_le_left _ _,min_le_right _ _,hC,True.intro⟩

theorem SlotInputs.directions {κ K u H : ℝ} {hu : d.s.β ≤ 1/100000000}
    (h : SlotInputs φ W d s m B κ hu)
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : Gauge.Board.SensorSetup W φ m B K u)
    (hclip : Alarm.OffBall.Clipping W φ (2*H) B)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B) (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hdeep : Alarm.OffBall.Clipping W φ (128*H) B) :
    OpenDirections φ W d s m B κ hu := by
  have hjets : Gauge.Board.DecisionJets W φ m B := Gauge.Board.sensor_jets W φ m B
  have hwidth : Gauge.Board.SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans hw.width,hw.localized⟩
  exact h.rules.direction
    hc hclip h₁ hhalf hdeep hjets hwidth hB hT hg

end Critical.Trajectory.Chart
