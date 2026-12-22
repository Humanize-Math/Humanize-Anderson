import Critical.OriginMassScreen
import Critical.OriginMatrixOperator

/-! Every previous insertion has range at most the test radius.
This gives a smooth field on a plane wave with a measured second
moment instead of an operator-norm bound on its rightmost factor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMatrixFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

theorem bare_smooth (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) (z : ℕ → Ω) :
    let a := h.contact hj.le hy
    SmoothAt (Outer.Modulation.shift k) (a.bare z) (Real.sqrt a.S)
      (prefactor s a.S / a.S) := by
  intro a
  have ha := a.positive
  obtain ⟨_,_,hc⟩ := prefactor_le s ha
  have hw := Real.sqrt_pos.mpr ha
  let hi := s.grid.onArc hj.le hy
  have hu : Real.sqrt a.S ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow];exact hi.short.trans (s.grid.stop.symm.trans_le (s.grid.unit s.grid.k le_rfl))⟩
  obtain ⟨b⟩ := Seed.cover hw
  have hb : ‖a.bare z‖ ≤ q.setup.potential/s.startTime := by
    rw [Contact.bare,norm_neg]
    exact h.bounded hj.le (restore W z)
  have hs := smooth_local k (b := b) hk hw hu le_rfl hb (fun i f hf => by
    have hh := h.face_inside hj z hw.le (Real.sqrt_le_sqrt hi.before) (b.center i) f hf
    rw [Contact.bare,ContinuousLinearMap.neg_apply]
    simpa only [neg_one_smul] using hh.smul (-1))
  exact ⟨hs.zero.trans hc,hs.one.trans (mul_le_mul_of_nonneg_left hc hw.le),
    hs.two.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))⟩

def fieldCost (j : ℕ) (R t : ℝ) :=
  h.startCost + j*layerCharge s t R + 4*(prefactor s t/t*h.liftCost j R t)

theorem response_shifts (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hr : 0 ≤ R) (ha : h.Activation j R) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    Shot.ShiftTests (ν₁) (Shot.liftOp a) k (Real.sqrt a.S) (h.liftCost j R a.S) ∧
    Shot.ShiftTests (ν₁) a.field k (Real.sqrt a.S) (h.fieldCost j R a.S) := by
  intro a
  have ht := a.positive
  have hp : 0 ≤ prefactor s a.S := le_trans (by norm_num) (prefactor_le s ht).1
  have hb := h.bare_tests hj.le hy hr ha hi k hk
  have hn := Shot.lift_tested a (by positivity) hb
    (h.green_shifts hj hy (-k) (negative_small k hk)) (Real.sqrt_nonneg _)
  have he : a.field = fun z => a.bare z + a.bare z * Shot.liftOp a z := by
    funext z
    rw [Shot.liftOp,Contact.field,Contact.bare,neg_mul,mul_neg,mul_neg,neg_neg,mul_assoc]
  refine ⟨hn,?_⟩
  rw [he]
  exact hb.add (hn.left (h.bare_smooth hj hy (-k) (negative_small k hk))
    (Real.sqrt_nonneg _) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
