import PaperAlignment.ShapeChordGrowth
import Critical.OriginMaskVelocity

/-! Mask differentiation along an arbitrary physical velocity,
including a signed profile source. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordInsertionOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def signedGain (m : Method q.setup) (j : ℕ) :=
  crudeGain m / gateRate m switch_exists.choose * (1+chordGain m)^j

theorem signedGate_pos (m : Method q.setup) : 0 < gateRate m switch_exists.choose := by
  have hd := q.setup.pos
  have hh := m.pos
  have hl := switch_exists.choose_spec.1
  unfold gateRate
  dsimp
  positivity

theorem signedGain_nonneg (m : Method q.setup) (j : ℕ) : 0 ≤ signedGain m j :=
  mul_nonneg (div_nonneg (crudeGain_nonneg m) (signedGate_pos m).le)
    (pow_nonneg (add_nonneg zero_le_one (chordGain_nonneg m)) j)

theorem signed_gate {l : ℕ} (hl : l < j) (hj : j ≤ s.grid.k) (z : ℕ → Ω) (D : Op)
    (x : UnitTorus) :
    |h.maskRate l z 0 (h.velocity 0 z D l) x| ≤
      gateRate m switch_exists.choose * s.grid.t (l+1) *
        ((1+amplification m)^l * (signedGain m j * ‖D‖)) := by
  have hi := h.chord_speed (hl.le.trans hj) 0 z D
  simp only [Prod.fst_zero,Prod.snd_zero,norm_zero,zero_mul,max_eq_right (norm_nonneg _)] at hi
  have ht := s.grid.pos (l+1)
  have hc := chordGain_nonneg m
  have hk := signedGate_pos m
  have hg := crudeGain_nonneg m
  have hD := norm_nonneg D
  have hY := hi.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hc) hl.le) hD)
  have h₀ : ‖(0:Input)‖*s.reserve ≤ (1+chordGain m)^j*‖D‖ := by
    rw [norm_zero,zero_mul]
    positivity
  refine (h.crude_mask_bound (hl.trans_le hj) z h₀ hY x).trans ?_
  have hJ := signedGain_nonneg m j
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (mul_nonneg hJ hD)
      (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m))))
    (mul_nonneg hk.le ht.le))
  unfold signedGain
  field_simp
  ring

open Shot

theorem signed_insertion (U : (ℕ → Ω) → Op)
    {σ : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (h.contact hj.le hy).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    ∀ z : ℕ → Ω,
      ‖secondQuad (h.chordEarlier j 0 U z) (fun i => (waveAt a z i : H)) k‖ ≤
        h.totalBill σ j z * (σ^2*(signedGain m j * ‖U z‖)) := by
  intro a
  intro z
  rw [chordEarlier,secondQuad_sum,totalBill,Finset.sum_mul]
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
      (4*D*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2*σ^6) =
      maskPrice m*(1+amplification m)^l*σ^4 * (σ^2*(signedGain m j * ‖U z‖)) := by
    have := s.grid.pos (l+1)
    unfold D maskPrice amplification
    field_simp
    ring
  refine (insertion_estimate a z (s.grid.pos (l+1)) s.rolling_good.2.1.1 hr hs hu hk ht
    hsym hd hκ hv he (s.grid.tiles l) (h.maskRate l z 0 (h.velocity 0 z (U z) l))
    q.setup.nonneg hD hq' hY (h.alarmCell l) (h.silent l z 0 _)).trans_eq ?_
  rw [bill,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hz' : z ∈ h.alarmCell l i <;> simp [hz']

end Room
end Gauge
end Critical.Shield.Method.Vary
