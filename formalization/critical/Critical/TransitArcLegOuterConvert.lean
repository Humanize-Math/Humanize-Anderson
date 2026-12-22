import Critical.TransitArcLegOuterAcross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterConvertSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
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

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}


variable {u : Coordinates.Kinetic} {hr' : 0 < t/512} {β₀ : ℝ}

theorem OuterUse.convert (e : OuterUse d t w δ B D β γ K)
    (h : Secure d t a M) (g : Secure d t a' (t/δ)) (hu : ‖u‖ ≤ 1/8) (hn : ‖u‖ ≤ 1/32)
    (hs : StronglyMeasurable (switchedColumn d h.positive hu h.small))
    (hf : OuterScale γ β₀ α K ξ C N) (ha : 0 ≤ A)
    (h₀ : SingleColumn W hr' (switchedColumn d h.positive hu h.small) w A N ξ C α)
    (hd : ∀ p q : UnitTorus, ∀ z, ‖physicalHeatSmoothedKernel hr'
      (switchedColumn d h.positive hu h.small z) (p,q)‖ ≤ A/blockScale w*(N*edge β₀ w p q)) :
    NearKernel W hr' (switchedColumn d h.positive hu g.small) w A N (ξ/2) C α := by
  have hw := e.pos
  have hp := zero_lt_one.trans_le hf.large
  have hb : 0 ≤ A/blockScale w := by unfold blockScale; positivity
  constructor
  · intro p
    have hh := e.column h g hu hn hs (by positivity) (h₀.across hf hw ha p.1 p.2)
    apply Bound.mono hh
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hf.price hb
  intro x R hR p q hpx _
  have hh := e.pair h g hu hs (by positivity) (h₀.across_pair hf hw ha hd hR hpx q)
  apply Bound.mono hh
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hp,mul_comm K,mul_comm _ N]
  exact mul_le_mul_of_nonneg_right hf.cheap (by positivity)

end Critical.LinearFlow.Meter
