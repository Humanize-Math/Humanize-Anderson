import PaperAlignment.ShapeChordInsertion
import Critical.OriginPointMask

/-! Mask differentiation along an arbitrary physical velocity,
including a signed profile source. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordOneMaskOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot

theorem signed_point (U : (ℕ → Ω) → Op)
    {σ : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (h.contact hj.le hy).S = σ^2)
    :
    let a := h.contact hj.le hy
    ∀ z : ℕ → Ω,
      ‖quadratic (h.chordEarlier j 0 U z) (waveAt a z 0 : H)‖ ≤
        h.totalBill σ j z * (signedGain m j * ‖U z‖) := by
  intro a
  intro z
  rw [chordEarlier,quadratic_sum,totalBill,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl' => ?_)
  have hl := Finset.mem_range.mp hl'
  obtain ⟨p,he,hp⟩ := h.face_medium hj hy z hs ht
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨hκ,hκ'⟩ := (Alarm.matrix_transfer hd (by unfold heatCost; positivity : 0 ≤ heatCost)).choose_spec
  have hv : p.Transfer σ (transferSlope q) := hκ' hs hu hπ h.cube p hp
  have hsym (i : I) (hi : squareSum (periodicFrequency 1 i) ≤ 128) : a.a.ω i ≤ 256 :=
    (h.cube.upper i).trans (by
      change 3/2*(1+squareSum (periodicFrequency 1 i)) ≤ 256
      linarith only [hi])
  have hr : Real.sqrt (s.grid.t (l+1)) ≤ σ := Real.sqrt_le_iff.mpr ⟨hs.le,
    (s.grid.increasing hl hj.le).trans ((s.grid.onArc hj.le hy).before.trans_eq ht)⟩
  let D := gateRate m switch_exists.choose * s.grid.t (l+1) *
    ((1+amplification m)^l * (signedGain m j * ‖U z‖))
  have hD : 0 ≤ D := by
    have := gateRate_nonneg m switch_exists.choose_spec.1.le
    have := amplification_nonneg m
    have := s.grid.pos (l+1)
    have := signedGain_nonneg m j
    unfold D
    positivity
  have hq' := h.signed_gate hl hj.le z (U z)
  have hY : q.setup.M/s.grid.t (l+1)*
      (4*D*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2*σ^4) =
      maskPrice m*(1+amplification m)^l*σ^4 * (signedGain m j * ‖U z‖) := by
    have := s.grid.pos (l+1)
    unfold D maskPrice amplification
    field_simp
    ring
  refine (point_insertion a z (s.grid.pos (l+1)) s.rolling_good.2.1.1 hr hs hu ht
    hsym hd hκ hv he (s.grid.tiles l) (h.maskRate l z 0 (h.velocity 0 z (U z) l))
    q.setup.nonneg hD hq' hY (h.alarmCell l) (h.silent l z 0 _)).trans_eq ?_
  rw [bill,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hz' : z ∈ h.alarmCell l i <;> simp [hz']

end Room
end Gauge
end Critical.Shield.Method.Vary
