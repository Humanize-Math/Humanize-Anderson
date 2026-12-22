import Critical.TransitArcLegOuterCross
import Critical.TransitArcLegTailCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterExchangeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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
local instance arcLegOuterExchangeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4


variable {M M' : ℝ} {a' : Coordinates.Kinetic}

theorem Secure.switch_reverse (h : Secure d t a M) (g : Secure d t a' M') (z : ℕ → Ω) :
    reaction d t a' z - reaction d t a z =
    reaction d t a z * (screen t a - screen t a') * reaction d t a' z := by
  rw [← neg_sub (reaction d t a z),resolvent_sub (h.solve z).1 (g.solve z).1,
    ← neg_mul,← mul_neg,neg_sub]

theorem switch_zero (t : ℝ) (a a' : Coordinates.Kinetic) :
    refSum t a' 0 = refSum t a 0 := by
  have hh (b : Coordinates.Kinetic) : refSymbol b 0 = 1 := by
    simp [refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency,gridPoint]
  rw [refSum,refSum,refShift,refShift,hh a',hh a]

theorem Secure.switched_exchange (h : Secure d t a M) (g : Secure d t a' M')
    (hx : ‖x‖ ≤ 1/8) (hn : ‖x‖ ≤ 1/32) :
    switchedColumn d h.positive hx g.small =
    switchedPair t a a' (reaction d t a') (fun _ => switchedGreen h.positive hx g.small)
      (switchedColumn d h.positive hx h.small) := by
  funext z
  have ha := (blank_short hx hn).secure h.positive h.small
  have hb := (blank_short hx hn).secure h.positive g.small
  have he : switchedGreen h.positive hx g.small - switchedGreen h.positive hx h.small =
      switchedGreen h.positive hx h.small * (screen t a - screen t a') *
        switchedGreen h.positive hx g.small := by
    rw [← blank_reaction h.positive hx hn g.small,← blank_reaction h.positive hx hn h.small,
      ← neg_sub (reaction (blank hx) t a ()),resolvent_sub (ha.solve ()).1 (hb.solve ()).1,
      ← neg_mul,← mul_neg,neg_sub]
  rw [switchedPair,switchedColumn,switchedColumn,switch_zero t a a',
    difference_exchange (resolvent_sub (g.solve z).1 (h.solve z).1) he,
    mul_smul_comm,smul_mul_assoc]

def twinGap {Z : Type} (R : Z → Op) (v : Z × Z) := R v.1 - R v.2

theorem Secure.switched_exchange_pair (h : Secure d t a M) (g : Secure d t a' M')
    (hx : ‖x‖ ≤ 1/8) :
    twinGap (switchedColumn d h.positive hx g.small) =
    switchedPair t a a' (fun v => reaction d t a' v.1) (fun v => reaction d t a' v.2)
      (twinGap (switchedColumn d h.positive hx h.small)) := by
  funext v
  simp only [twinGap,switchedPair,switchedColumn,← smul_sub,sub_sub_sub_cancel_right]
  rw [switch_zero t a a',
    difference_exchange (resolvent_sub (g.solve v.1).1 (h.solve v.1).1) (h.switch_reverse g v.2),
    mul_smul_comm,smul_mul_assoc]

theorem moved_switched_pair (d : Modes.Sample (ℕ → Ω)) (t : ℝ)
    (a a' : Coordinates.Kinetic) (Q : (ℕ → Ω) → Op) :
    moved d t a Q a' = switchedPair t a a' (reaction d t a') (reaction d t a') Q := by
  funext z
  simp only [moved,transport,switchedPair,← neg_sub (screen t a) (screen t a'),
    mul_neg,neg_mul,sub_neg_eq_add]

end Critical.LinearFlow.Meter
