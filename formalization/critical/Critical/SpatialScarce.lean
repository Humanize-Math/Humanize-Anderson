import Critical.SpatialRare

/-! The common probabilistic input for screened constant-mode
observations with the physical or the identity screening symbol. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}

variable {J : ℝ}

def Scarce (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ) : Prop :=
  ∃ γ₀ > (0:ℝ), ∀ b γ d K : ℝ, 0 < b → 0 < γ → γ ≤ γ₀ → 0 < d → d ≤ 1 → 1 ≤ K →
    ∃ H : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ (s : Method.Vary.Gauge W φ m B M) {x : Trajectory.Body} {j : ℕ} {t : ℝ},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t j → Method.priorSafe (s.sample x) P j →
      Method.nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      Rare (s.sample x) W j t b γ d K H

end Critical.Shield.Spatial
