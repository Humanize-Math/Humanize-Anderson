import Critical.TransitArcLegTable

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {C : ℝ}

theorem ColumnRows.thermal (h : ColumnRows W p a₀ d (line a s) (-a) η K D κ)
    (g : MotionRows W p a₀ (line a s) (-a) Q σ K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (hd : 0 < D)
    (hc : 0 ≤ K) (hn : 0 < η) (hs : 0 ≤ σ) :
    ThermalLegs ν₀ a₀ p d a s Q η σ (rowFactor κ K) D (κ/8) := by
  obtain ⟨h₁,h₂⟩ := h.fields ht hu hk hd hc hn
  obtain ⟨h₃,h₄⟩ := g.fields ht hu hk hd hc hs
  rw [norm_neg] at h₂ h₄
  exact noise_legs ht hd h₁ h₂ h₃ h₄

theorem ColumnRows.terminal (h : ColumnRows W p a₀ d a L (Real.sqrt N) K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (hc : 0 ≤ K) (hn : 0 < N)
    (hh : LegPrices (rowFactor κ K) D (κ/8) Z) :
    EndLegs ν₀ d t a L N Z := by
  obtain ⟨h₁,h₂⟩ := h.fields ht hu hk hh.width hc (Real.sqrt_pos.mpr hn)
  exact noise_end ht hh h₁ h₂

end Critical.LinearFlow.Meter
