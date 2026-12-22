import Critical.TransitArcLegAction

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegRateSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem FourthLeg.increase {ν : ProbabilityMeasure Ω} {H : Ω → E₀}
    (h : FourthLeg ν H A) (he : A ≤ B) : FourthLeg ν H B := by
  have hh := pow_le_pow_left₀ h.positive he 2
  exact ⟨h.positive.trans he,h.meas,⟨sq_nonneg _,h.energy.nn,h.energy.meas,h.energy.int,
    h.energy.bound.trans (pow_le_pow_left₀ (sq_nonneg _) hh 2)⟩⟩

theorem NoiseLeg.increase (h : NoiseLeg W b F A D κ) (he : A ≤ B) :
    NoiseLeg W b F B D κ := by
  refine ⟨h.positive.trans he,fun i => (h.moment i).increase he,?_⟩
  intro i R hR
  obtain ⟨U,hm,hU,h₀⟩ := h.close i R hR
  exact ⟨U,hm,hU.increase he,h₀.increase (mul_le_mul_of_nonneg_right he
    (by unfold clusterTail; positivity))⟩

def rowFactor (κ K : ℝ) := 1 + packing κ*(2*K)

theorem VectorRows.price (h : VectorRows W p Q A D κ) (ht : 0 < t) (hu : t ≤ 1)
    (hk : 0 < κ) (ha : 0 ≤ A) (hd : 0 < D) (he : ∀ z, F z = Q z e₀)
    (hc : 0 ≤ C) (h₁ : A = K*C) (h₂ : B = rowFactor κ K*C) :
    NoiseLeg W p F B D (κ/8) := by
  refine (h.noise (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hk ha hd he).increase ?_
  rw [h₁,h₂,rowFactor]
  linarith only [hc]

end Critical.LinearFlow.Meter
