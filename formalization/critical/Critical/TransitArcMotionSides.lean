import Critical.TransitArcLegOuterLift
import Critical.TransitArcMotionGap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionSidesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

variable {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}

variable {u : Coordinates.Kinetic} {hr' : 0 < t/512}


variable {U : (ℕ → Ω) → Op} {X : Op}

theorem motion_edge_le (hw : 0 < w) (hg : 0 < γ) (x y : UnitTorus) : edge γ w x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hg.le) (div_nonneg dist_nonneg hw.le))

theorem motion_uniform (hw : 0 < w) (hg : 0 < γ) (ha : 0 ≤ A)
    (h : ∀ i j, EntryPrice μ₀ hr Q i j A) (p q : UnitTorus) :
    Across μ₀ hr Q p q w γ A := by
  intro i j
  refine ⟨A,h i j,?_⟩
  have he : 0 ≤ edge γ w q j := (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (mul_nonneg he ha) (motion_edge_le hw hg p i)).trans
    (mul_le_of_le_one_left ha (motion_edge_le hw hg q j))

structure MotionSides (P : ProbabilityMeasure Ω) (hr : 0 < r)
    (X : Op) (U Q : (ℕ → Ω) → Op) (A : ℝ) : Prop where
  left : ∀ x y, EntryPrice (Seed.product P : Measure (ℕ → Ω)) hr (motionLeft X U Q) x y A
  right : ∀ x y, EntryPrice (Seed.product P : Measure (ℕ → Ω)) hr (motionRight X U Q) x y A

theorem OuterUse.halves (e : OuterUse d t w δ B D β γ K)
    (ha : ‖a‖ ≤ 1/8) (g : Secure d t a' (t/δ))
    (hs : StronglyMeasurable Q) (hA : 0 ≤ A)
    (hf : ∀ x y, EntryPrice μ₀ hr' Q x y A) :
    MotionSides P hr' (screen t a-screen t a') (reaction d t a') Q (K*A) := by
  have he := motion_uniform e.pos e.rule.positive hA hf
  have hj : StronglyMeasurable (fun _ : ℕ → Ω => (0:Op)) := stronglyMeasurable_const
  have hv : ∀ _ : ℕ → Ω, OuterCap hr' (0:Op) w D β := by
    intro v x y
    have := e.base.pos
    simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,inner_zero_right,norm_zero]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hu := e.strong g
  constructor
  · intro x y
    have h := e.rule.pass e.pos e.small e.scale e.time hr' ha g.small hu hj hs
      (fun z => e.samples g z hr') hv hA (he x y)
    simpa only [EntryPrice,motionLeft,switchedPair,mul_zero,add_zero,mul_one] using h
  intro x y
  have h := e.rule.pass e.pos e.small e.scale e.time hr' ha g.small hj hu hs
    hv (fun z => e.samples g z hr') hA (he x y)
  simpa only [EntryPrice,motionRight,switchedPair,zero_mul,add_zero,one_mul] using h

theorem motion_left_strong (hu : StronglyMeasurable U) (hq : StronglyMeasurable Q) :
    StronglyMeasurable (motionLeft X U Q) :=
  (stronglyMeasurable_const.add (hu.mul stronglyMeasurable_const)).mul hq

theorem motion_right_strong (hu : StronglyMeasurable U) (hq : StronglyMeasurable Q) :
    StronglyMeasurable (motionRight X U Q) :=
  hq.mul (stronglyMeasurable_const.add (stronglyMeasurable_const.mul hu))

end Critical.LinearFlow.Meter
