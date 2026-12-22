import Critical.TransitArcRawSolve
import Critical.TransitArcLegCharge

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanMoveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcMeanMoveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

variable {e : Modes.Sample Ω} {α : ℕ → ℝ} {Y₀ : ℝ → Modes.Sample Ω}


theorem Secure.move_action (h : Secure d t a M) (g : Secure d t x B)
    (F₀ : UnitTorusDomain → E₀) (hQ : ∀ f : E₀, Q z f = -reaction d t a z (F₀ (h.rawState z f)))
    (f : E₀) :
    moved d t a Q x z f = -reaction d t x z (F₀ (g.rawState z f)) := by
  let R := reaction d t a z
  let S := reaction d t x z
  let X := screen t x - screen t a
  have hh : R-S = R*X*S := resolvent_sub (h.solve z).1 (g.solve z).1
  have hg : S-R = S*(-X)*R := by
    unfold X
    rw [neg_sub]
    exact resolvent_sub (g.solve z).1 (h.solve z).1
  have hl : (1-S*X)*R = S := by
    rw [mul_neg,neg_mul] at hg
    rw [sub_mul,one_mul]
    have hk : S*X*R = R-S := by rw [← neg_sub S,hg,neg_neg]
    rw [hk,sub_sub_cancel]
  have hr : R*(1-X*S) = S := by rw [mul_sub,mul_one,← mul_assoc,← hh,sub_sub_cancel]
  have he : h.rawState z ((1-X*S) f) = g.rawState z f :=
    Subtype.ext (congrArg (fun V : Op => V f) hr)
  change ((1-S*X)*Q z*(1-X*S)) f = -S (F₀ (g.rawState z f))
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hQ,he,map_neg]
  exact congrArg (fun V : Op => -(V (F₀ (g.rawState z f)))) hl

end Critical.LinearFlow.Meter
