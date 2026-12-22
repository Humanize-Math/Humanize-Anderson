import Critical.TransitArcGateMass
import Critical.ScoreHeatAligned

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance arcMassCalibratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary





variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)


variable {φ W d s m e}
open Alarm.Selection


theorem Calibrated.mass_clipping {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hu : 2*d.s.β ≤ 1) (h : Alarm.OffBall.Clipping W φ H B) :
    Alarm.OffBall.Clipping W φ (|(doubleMethod m hu).badRate|+12) B := by
  have he : (doubleMethod m hu).badRate = m.badRate + d.s.β := by
    change 2*m.uniformRate switch_exists.choose + 2*d.s.β =
      2*m.uniformRate switch_exists.choose + d.s.β + d.s.β
    ring
  have hh : |(doubleMethod m hu).badRate|+12 ≤ H := by
    rw [he]
    have hi := abs_add_le m.badRate d.s.β
    rw [abs_of_pos s.beta] at hi
    linarith only [hi,hc.price,Gauge.crudePrice_ge m,hu]
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hh]) i.length_pos.le))⟩

theorem Calibrated.mass_intervals {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hβ : 2*d.s.β ≤ 1/100000000)
    (h : Alarm.OffBall.Clipping W φ H B) (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₄ : SeedRange φ (Seed.copy W 0) (2*d.s.β) 2 B) (V : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ M in atTop,
      GateMassBound W φ m B J V M ∧ GateMassInterval W φ m B J V M R := by
  have hu : 2*d.s.β ≤ 1 := by linarith only [hβ]
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  obtain ⟨g⟩ := hc.family
  refine gate_mass_intervals m g hc.basis.normalized hh hB
    (by linarith only [hc.gap,s.beta]) hu hβ hT h₁ (hc.mass_clipping hu h)
    (gate_gauges m hc.step h₂) (gate_gauges m.half ?_ h₃)
    (gate_gauges (doubleMethod m hu) ?_ h₄) V
  · exact (half_le_self s.beta.le).trans hc.step
  change 2*d.s.β ≤ 10*s.δ
  linarith only [hc.half_gap,s.beta]

end Critical.Trajectory.Chart
