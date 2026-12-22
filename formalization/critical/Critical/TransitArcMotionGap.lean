import Critical.TransitArcLegOuterExchange

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionGapSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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




open Trajectory.Body
local instance arcMotionGapOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4


variable {M M' : ℝ} {a' : Coordinates.Kinetic}

private theorem motion_split {H : Type*} [Ring H] {R S U V X : H}
    (hu : U-V = (1+U*X)*(R-S)*(1+X*V)) (F G : H) :
    (1+U*X)*F*(1+X*U) - (1+V*X)*G*(1+X*V) =
      (1+U*X)*(F-G + F*(1+X*U)*X*(R-S) + (R-S)*X*((1+V*X)*G))*(1+X*V) := by
  calc
    _ = (1+U*X)*(F-G)*(1+X*V) +
        (1+U*X)*F*X*(U-V) + (U-V)*X*G*(1+X*V) := by noncomm_ring
    _ = _ := by
      rw [hu]
      simp only [mul_add,add_mul,mul_one,one_mul,mul_sub,sub_mul,mul_assoc]
      abel

def motionRight (X : Op) (U Q : (ℕ → Ω) → Op) (v : ℕ → Ω) := Q v*(1+X*U v)

def motionLeft (X : Op) (U Q : (ℕ → Ω) → Op) (v : ℕ → Ω) := (1+U v*X)*Q v

def motionGap (X : Op) (U R Q : (ℕ → Ω) → Op) (v : (ℕ → Ω) × (ℕ → Ω)) :=
  twinGap Q v + motionRight X U Q v.1 * X * twinGap R v +
    twinGap R v * X * motionLeft X U Q v.2

theorem Secure.moved_gap (h : Secure d t a M) (g : Secure d t a' M') :
    twinGap (moved d t a Q a') =
    switchedPair t a a' (fun v => reaction d t a' v.1) (fun v => reaction d t a' v.2)
      (motionGap (screen t a-screen t a') (reaction d t a') (reaction d t a) Q) := by
  rw [moved_switched_pair]
  funext v
  exact motion_split
    (difference_exchange (resolvent_sub (g.solve v.1).1 (h.solve v.1).1) (h.switch_reverse g v.2))
    (Q v.1) (Q v.2)

end Critical.LinearFlow.Meter
