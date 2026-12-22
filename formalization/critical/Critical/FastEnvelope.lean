import Critical.FastProbe
import Critical.FastMoments

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastEnvelopeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
local instance fastEnvelopeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {P : Ω → Op}

structure Mark (P : Ω → Op) : Prop where
  symmetric : ∀ z, Symmetric (P z)
  measurable : ∀ f, Measurable (fun z => P z f)
  bounded : ∃ J : ℝ, 0 ≤ J ∧ ∀ z, ‖P z‖ ≤ J

def Mark.envelope (g : Mark P) : OpMoment (fun _ z => P z) where
  bound := g.bounded.choose
  nonneg := g.bounded.choose_spec.1
  size _ _ := g.bounded.choose_spec.2
  meas _ _ := g.measurable
  cont _ := continuousOn_const

namespace Safe
variable (h : Safe d t a M) (g : Mark P)
include h

theorem reaction_cont (z : Ω) : ContinuousOn (fun s => reaction d t (line a s) z) (Icc 0 1) := by
  intro s hs
  have ht := screen_cont h.origin.positive h.origin.small s hs
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hw : Tendsto (fun u => M * ‖screen t (line a s)-screen t (line a u)‖ * M)
      (𝓝[Icc 0 1] s) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero,zero_mul] using
      (((tendsto_const_nhds (x := screen t (line a s))).sub ht).norm.const_mul M).mul_const M
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hw
  filter_upwards [self_mem_nhdsWithin] with u hu
  have he := (h u hu).solve z
  have he' := (h s hs).solve z
  have hm := h.origin.amount
  rw [resolvent_sub he.1 he'.1]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _))) he'.2 (norm_nonneg _) (by positivity))

def inverseMom : OpMoment (fun s => reaction d t (line a s)) where
  bound := M
  nonneg := h.origin.amount.le
  size _ hs z := ((h _ hs).solve z).2
  meas _ hs f := (ContinuousLinearMap.apply ℂ E₀ f).measurable.comp (h _ hs).measurable
  cont := h.reaction_cont

def moveMom : OpMoment (fun s => moved d t a P (line a s)) :=
  let one : OpMoment (fun _ (_ : Ω) => (1:Op)) := OpMoment.fixed continuousOn_const
  let change := (OpMoment.fixed (Ω := Ω) (screen_cont h.origin.positive h.origin.small)).sub
    (OpMoment.fixed (F := fun _ => screen t a) continuousOn_const)
  ((one.sub (h.inverseMom.mul change)).mul g.envelope).mul (one.sub (change.mul h.inverseMom))

def symbolMom (k : I) : Moment 0 1 (fun s (_ : Ω) => refSum t (line a s) k) :=
  Envelope.fixed (fun _ hs => (refSum_deriv h.origin.positive h.origin.small hs k).continuousAt.continuousWithinAt)

def vectorMom (k : I) : VectorMoment 0 1 (fun s => vector d t (line a s) k) :=
  let e := Envelope.const (Ω := Ω) (torusOperatorMode 1 k)
  Envelope.vecSub ((h.inverseMom.act e).weight (h.symbolMom k)) e

def markedMom (k : I) : VectorMoment 0 1 (fun s => markedVector d t a P (line a s) k) :=
  ((h.moveMom g).act (Envelope.const (torusOperatorMode 1 k))).weight (h.symbolMom k)

def ordinaryMom (k : I) : Moment 0 1 (fun s => ordinary d t (line a s) k) :=
  let e := Envelope.const (Ω := Ω) (torusOperatorMode 1 k)
  Envelope.sub ((Envelope.fixed (f := fun s => (refSum t (line a s) k)^2)
    (show ContinuousOn (fun s => (refSum t (line a s) k)^2) (Icc 0 1) from
      fun _ hs => ((refSum_deriv h.origin.positive h.origin.small hs k).continuousAt.pow 2).continuousWithinAt)).mul (Envelope.scalar e (h.inverseMom.act e))) (h.symbolMom k)

def tangentMom (k : I) : Moment 0 1 (fun s => tangentEntry d t a P (line a s) k) :=
  let e := Envelope.const (Ω := Ω) (torusOperatorMode 1 k)
  (Envelope.fixed (f := fun s => (refSum t (line a s) k)^2)
    (show ContinuousOn (fun s => (refSum t (line a s) k)^2) (Icc 0 1) from
      fun _ hs => ((refSum_deriv h.origin.positive h.origin.small hs k).continuousAt.pow 2).continuousWithinAt)).mul (Envelope.scalar e ((h.moveMom g).act e))

def connectorMom : OpMoment (Ω := Ω) (fun s _ => connector t a s) :=
  OpMoment.fixed (connector_cont h.origin.positive h.origin.small)

def energyMom (k : I) : Moment 0 1 (fun s => energy d t a s k) :=
  Envelope.scalar (h.vectorMom k) (h.connectorMom.act (h.vectorMom k))

def markedEnergyMom (k : I) : Moment 0 1 (fun s => markedEnergy d t a P s k) :=
  Envelope.add
    (Envelope.scalar (h.markedMom g k) (h.connectorMom.act (h.vectorMom k)))
    (Envelope.scalar (h.vectorMom k) (h.connectorMom.act (h.markedMom g k)))

def coeffMom (k : I) : Moment 0 1 (fun s (_ : Ω) => 2 * metricSymbol (-a) k * free t a s k) :=
  Envelope.fixed (continuousOn_const.mul
    ((show ContinuousOn (fun s => refSum t (line a s) k) (Icc 0 1) from
      fun _ hs => (refSum_deriv h.origin.positive h.origin.small hs k).continuousAt.continuousWithinAt).inv₀
      fun _ hs => (refSum_pos h.origin.positive (h _ hs).small k).ne'))

def measurements : Segment (fun s => ordinary d t (line a s))
    (reference a (free t a) (fun s => ordinary d t (line a s)) (energy d t a))
    (fun s => tangentEntry d t a P (line a s))
    (remainder a (free t a) (fun s => tangentEntry d t a P (line a s)) (markedEnergy d t a P)) where
  ordinary := h.ordinaryMom
  physical := h.tangentMom g
  metric k := Envelope.add (Envelope.fixed continuousOn_const)
    (Envelope.sub ((h.coeffMom k).mul (h.ordinaryMom k)) (h.energyMom k))
  mixed k := Envelope.sub ((h.coeffMom k).mul (h.tangentMom g k)) (h.markedEnergyMom g k)
  step _ hs := h.ordinary_deriv hs
  step' _ hs k z := h.tangent_deriv (g.symmetric z) hs k

end Safe
end Critical.LinearFlow.Meter

