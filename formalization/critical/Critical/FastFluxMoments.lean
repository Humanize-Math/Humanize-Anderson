import Critical.FastScreenFlux
import Critical.AlarmMassChange

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastscreenfluxAlarmMassChangeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
local instance fastFluxMomentOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {L : Coordinates.Kinetic} {σ H : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace OpMoment
variable {F : ℝ → Ω → Op}
def scaled (h : OpMoment F) (σ : ℝ) : OpMoment (fun s z => σ • F s z) where
  bound := ‖σ‖*h.bound
  nonneg := mul_nonneg (norm_nonneg _) h.nonneg
  size t ht z := (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h.size t ht z)
    (norm_nonneg _))
  meas _ hs f := by
    simp only [ContinuousLinearMap.smul_apply]
    exact (h.meas _ hs f).const_smul σ
  cont z := continuousOn_const.smul (h.cont z)

def scalar (h : OpMoment F) (e : E₀) : Moment 0 1 (fun s z => entry e (F s z)) :=
  Envelope.scalar (Envelope.const _) (h.act (Envelope.const _))

end OpMoment

namespace Secure
variable (h : Secure d s a H) (g : Secure d t a M)

def frozen : OpMoment (fun _ => reaction d s a) where
  bound := H
  nonneg := h.amount.le
  size _ _ z := (h.solve z).2
  meas _ _ f := (ContinuousLinearMap.apply ℂ E₀ f).measurable.comp h.measurable
  cont _ := continuousOn_const

include h in
theorem ordinary_mem (k : I) : MemLp (ordinary d s a k) 2 μ := by
  let e := torusOperatorMode 1 k
  let m := refSum s a k
  let C : Moment 0 1 (fun _ (_ : Ω) => m) := Envelope.fixed continuousOn_const
  exact (Envelope.sub ((h.frozen.scalar e).scale (m^2)) C).memLp
    (left_mem_Icc.mpr zero_le_one)

include h in
theorem ordinary_cov (k : I) : ProbabilityTheory.variance (ordinary d s a k) μ =
    cov μ (ordinary d s a k) (ordinary d s a k) := by
  let e := torusOperatorMode 1 k
  let m := refSum s a k
  let C : Moment 0 1 (fun _ (_ : Ω) => m) := Envelope.fixed continuousOn_const
  exact (Envelope.sub ((h.frozen.scalar e).scale (m^2)) C).variance_eq
    (left_mem_Icc.mpr zero_le_one)

include h in
theorem observed_mem (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) :
    MemLp (observed d s a L P σ) 2 μ := by
  let E : OpMoment (fun _ (_ : Ω) => screenJet s a L) := OpMoment.fixed continuousOn_const
  let F := (hp.envelope.scaled σ⁻¹).sub ((h.frozen.mul E).mul h.frozen)
  exact ((F.scalar (torusOperatorMode 1 0)).scale ((refSum s a 0)^2)).memLp
    (left_mem_Icc.mpr zero_le_one)

include h g

theorem transport_mark (hp : Mark P) : Mark (changeScreen d s t a P) := by
  let C : OpMoment (fun _ (_ : Ω) => screen t a-screen s a) :=
    OpMoment.fixed continuousOn_const
  let E : OpMoment (fun _ (_ : Ω) => (1:Op)) := OpMoment.fixed continuousOn_const
  let Y := ((E.sub (g.frozen.mul C)).mul hp.envelope).mul (E.sub (C.mul g.frozen))
  have hs := symm_diff (screen_symmetric g.positive g.small) (screen_symmetric h.positive h.small)
  exact ⟨fun z => transport_symm (g.symmetric z) hs (hp.symmetric z),
    Y.meas _ (left_mem_Icc.mpr zero_le_one),
    Y.bound,Y.nonneg,Y.size _ (left_mem_Icc.mpr zero_le_one)⟩

theorem flow_mem : MemLp (heatFlow d s t a) 2 μ := by
  apply ((g.ordinary_mem (μ := μ) 0).sub (h.ordinary_mem 0)).ae_eq
  exact ae_of_all _ fun z => by
    change ordinary d t a 0 z-ordinary d s a 0 z = _
    rw [h.increment g z,add_sub_cancel_left]

theorem flow_mark_mem (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) :
    MemLp (heatMark d s t a L P σ) 2 μ := by
  apply ((g.observed_mem (μ := μ) L (h.transport_mark g hp) σ).sub (h.observed_mem L hp σ)).ae_eq
  exact ae_of_all _ fun z => by
    change observed d t a L (changeScreen d s t a P) σ z-observed d s a L P σ z = _
    rw [h.marked_increment g L hp σ z,add_sub_cancel_left]

end Secure
end Critical.LinearFlow.Meter

