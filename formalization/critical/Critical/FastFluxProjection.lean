import Critical.FastFluxMoments
import Critical.FastGain
import Critical.FastProjectedArc

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastfluxmomentsFastGainSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def primary (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) :=
  cov μ (ordinary d t a 0) (ordinary d t a 0)

def velocity (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) := 2*cov μ (ordinary d t a 0) (observed d t a L P σ)

namespace Secure
variable (h : Secure d s a H) (g : Secure d t a M)
include h g

theorem primary_step :
    primary μ d t a = primary μ d s a + gain μ (ordinary d s a 0) (heatFlow d s t a) :=
  gain_eq (h.ordinary_mem 0) (h.flow_mem g) (h.increment g)

theorem velocity_step (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) :
    velocity μ d t a L (changeScreen d s t a P) σ =
      velocity μ d s a L P σ + gainMark μ (ordinary d s a 0) (heatFlow d s t a)
        (observed d s a L P σ) (heatMark d s t a L P σ) :=
  gain_mark_eq (h.ordinary_mem 0) (h.flow_mem g) (h.observed_mem L hp σ)
    (h.flow_mark_mem g L hp σ) (h.increment g) (h.marked_increment g L hp σ)

end Secure

namespace Safe
variable (h : Safe d t a M)

include h in
theorem tangent_mem (hp : Mark P) (k : I) : MemLp (tangentEntry d t a P a k) 2 μ := by
  simpa only [line,sub_zero,one_smul] using (h.tangentMom hp k).memLp (μ := μ)
    (left_mem_Icc.mpr zero_le_one)

include h in
theorem jet_mem (L : Coordinates.Kinetic) : MemLp (jetEnergy d t a L) 2 μ := by
  let E : OpMoment (fun _ (_ : Ω) => screenJet t a L) := OpMoment.fixed continuousOn_const
  simpa only [line,sub_zero,one_smul,jetEnergy,quadratic] using
    (Envelope.scalar (h.vectorMom 0) (E.act (h.vectorMom 0))).memLp (μ := μ)
      (left_mem_Icc.mpr zero_le_one)

include h in
theorem velocity_diff (hw : 0 < W) (L : Coordinates.Kinetic) (hp : Mark P) :
    (measuredShift μ N t a d P a).1-W*velocity μ d t a L P (W/N) =
      W*(2*cov μ (ordinary d t a 0) (jetEnergy d t a L)) := by
  have he : observed d t a L P (W/N) =
      (fun z => (W/N)⁻¹*tangentEntry d t a P a 0 z) - jetEnergy d t a L :=
    funext (h.origin.observed_eq _ _ _)
  have ht : MemLp (fun z => (W/N)⁻¹*tangentEntry d t a P a 0 z) 2 μ :=
    (h.tangent_mem hp 0).const_mul _
  rw [measuredShift,shift,drift_eq,velocity,he,cov_swap μ _ (_-_),
    cov_diff ht (h.jet_mem L) (h.origin.ordinary_mem 0),cov_scale_left,
    cov_swap μ (jetEnergy _ _ _ _),cov_swap μ (tangentEntry _ _ _ _ _ _)]
  field_simp
  ring

end Safe

/-- Only cycle projections of the kernel and the marked column
are needed at the last node. -/
structure Finish (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (W N D A H : ℝ) : Prop where
  measured : reading μ N t d a ∈ box D
  model : (N*primary μ d t a,a) ∈ box D
  mean : ∀ i j, |cosine (Meter.mean μ (ordinary d t a)) i j| ≤ A/2
  connected : |2*cov μ (ordinary d t a 0) (jetEnergy d t a L)| ≤ A/N
  marked : ∀ i j, |cosine (Meter.mean μ (tangentEntry d t a P a) +
      metricSymbol ((W/N) • L)) i j| ≤ A*(W/N)/2
  capacity : |N*velocity μ d t a L P (W/N)| ≤ H
  direction : ‖L‖ ≤ H

theorem Finish.close (h : Finish μ d t a L P W N D A H) (g : Safe d t a M)
    (hw : 0 < W) (hp : Mark P) :
    Close (reading μ N t d a) (measuredShift μ N t a d P a) a L
      (primary μ d t a) (velocity μ d t a L P (W/N)) W N D A H := by
  refine ⟨h.measured,h.model,?_,?_,?_,?_,h.capacity,h.direction⟩
  · have hh := h.mean 0 0
    simp only [reading,raw,primary,g.origin.ordinary_cov,sub_self,abs_zero]
    linarith only [hh,abs_nonneg (cosine (Meter.mean μ (ordinary d t a)) 0 0)]
  · rw [reading,raw,add_sub_cancel_left]
    exact ten_bound _ h.mean
  · rw [g.velocity_diff hw L hp,abs_mul,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left h.connected hw.le).trans_eq (by ring)
  · have he := ten_bound _ h.marked
    rw [ten_add,cancels,← sub_eq_add_neg] at he
    exact he

end Critical.LinearFlow.Meter

