import Critical.TransitArcLegOuterExchange
import Critical.TransitArcLegOuterRule
import Critical.TransitArcLegTiltPoints
import Critical.TransitArcLegTailApply

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterLiftSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

variable {u : Coordinates.Kinetic} {hr' : 0 < t/512}

structure OuterUse (d : Modes.Sample (ℕ → Ω)) (t w δ B D β γ K : ℝ) : Prop where
  base : OuterBase δ B D β
  rule : OuterRule D β γ K
  pos : 0 < w
  small : w ≤ 1
  scale : 2*Real.pi*w ≤ 1
  time : w^2 = t
  samples : ∀ {a : Coordinates.Kinetic}, Secure d t a (t/δ) →
    ∀ z (hr : 0 < t/512), OuterCap hr (reaction d t a z) w D β
  strong : ∀ {a : Coordinates.Kinetic}, Secure d t a (t/δ) →
    StronglyMeasurable (reaction d t a)

variable {h : Secure d t a M} {g : Secure d t a' (t/δ)} {hu : ‖u‖ ≤ 1/8}

omit [StandardBorelSpace Ω] in
theorem OuterUse.column (e : OuterUse d t w δ B D β γ K)
    (h : Secure d t a M) (g : Secure d t a' (t/δ)) (hu : ‖u‖ ≤ 1/8) (hn : ‖u‖ ≤ 1/32)
    (hs : StronglyMeasurable (switchedColumn d h.positive hu h.small))
    (ha : 0 ≤ A) (hf : Across μ₀ hr' (switchedColumn d h.positive hu h.small) x y w γ A) :
    EntryPrice μ₀ hr' (switchedColumn d h.positive hu g.small) x y (K*A) := by
  rw [h.switched_exchange g hu hn]
  exact e.rule.pass e.pos e.small e.scale e.time hr' h.small g.small
    (e.strong g) stronglyMeasurable_const hs (fun z => e.samples g z hr')
    (fun _ => e.base.free e.pos e.small e.scale e.time h.positive hr' hu g.small hn) ha hf

theorem OuterUse.pair (e : OuterUse d t w δ B D β γ K)
    (h : Secure d t a M) (g : Secure d t a' (t/δ)) (hu : ‖u‖ ≤ 1/8)
    (hs : StronglyMeasurable (switchedColumn d h.positive hu h.small))
    (ha : 0 ≤ A)
    (hf : Across (Twin.law μ₀ (rawInfo W S).le) hr'
      (twinGap (switchedColumn d h.positive hu h.small)) x y w γ A) :
    EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr'
      (twinGap (switchedColumn d h.positive hu g.small)) x y (K*A) := by
  rw [h.switched_exchange_pair g hu]
  exact e.rule.pass e.pos e.small e.scale e.time hr' h.small g.small
    ((e.strong g).comp_measurable measurable_fst) ((e.strong g).comp_measurable measurable_snd)
    ((hs.comp_measurable measurable_fst).sub (hs.comp_measurable measurable_snd))
    (fun v => e.samples g v.1 hr') (fun v => e.samples g v.2 hr') ha hf

omit [StandardBorelSpace Ω] in
theorem OuterUse.motion (e : OuterUse d t w δ B D β γ K)
    (ha : ‖a‖ ≤ 1/8) (g : Secure d t a' (t/δ))
    (hs : StronglyMeasurable Q) (hA : 0 ≤ A) (hf : Across μ₀ hr' Q x y w γ A) :
    EntryPrice μ₀ hr' (moved d t a Q a') x y (K*A) := by
  rw [moved_switched_pair]
  exact e.rule.pass e.pos e.small e.scale e.time hr' ha g.small (e.strong g)
    (e.strong g) hs (fun z => e.samples g z hr') (fun z => e.samples g z hr') hA hf

end Critical.LinearFlow.Meter
