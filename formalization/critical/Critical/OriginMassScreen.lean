import Critical.OriginMassLayer

/-! Commutator estimates for the actual inverse used by a moving
gauge. Only the time of the current face enters the rescaling. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassScreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem face_inside (hj : j < s.grid.k) (z : ℕ → Ω) {r : ℝ} (hr : 0 ≤ r)
    (ht : Real.sqrt (s.grid.t j) ≤ r) (x : UnitTorus) (f : H)
    (hf : Inside f x r) :
    Inside ((h.stage j).V (restore W z) f) x (2*r) := by
  let v := restore W z
  have hh (l : ℕ) : (h.play l l).V (h.deck l v) = (h.stage l).V v := by
    cases l with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 (k+1) v k (Nat.le_succ k) (fun _ => true)
  rw [← hh j,two_mul]
  exact Alarm.propagate h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j hr hj ht (h.deck j v) hf

def prefactor (s : Gauge W φ m B A) (t : ℝ) :=
  1024+β⁻¹ + 8000000*(q.setup.potential/s.startTime)*t

theorem prefactor_le (s : Gauge W φ m B A) {t : ℝ} (ht : 0 < t) :
    1024 ≤ prefactor s t ∧ β⁻¹ ≤ prefactor s t ∧
    8000000*(q.setup.potential/s.startTime) ≤ prefactor s t / t := by
  have hb := q.beta
  have hn := q.setup.bound
  have hp := s.startTime_pos
  unfold prefactor
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)),
    le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [le_div_iff₀ ht]
  exact le_add_of_nonneg_left (by positivity)

theorem green_shifts (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) (z : ℕ → Ω) :
    let a := h.contact hj.le hy
    SmoothAt (Outer.Modulation.shift k) (a.G z) (Real.sqrt a.S)
      (400*(prefactor s a.S)^9*a.S) := by
  intro a
  let D := prefactor s a.S
  have ha := a.positive
  obtain ⟨hD,hβ,hc⟩ := prefactor_le s ha
  change 1024 ≤ D at hD
  have hw := Real.sqrt_pos.mpr ha
  let hi := s.grid.onArc hj.le hy
  have hu : Real.sqrt a.S ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow];exact hi.short.trans (s.grid.stop.symm.trans_le (s.grid.unit s.grid.k le_rfl))⟩
  obtain ⟨b⟩ := Seed.cover hw
  obtain ⟨hl,hr⟩ := Outer.frozen_steps a z
  refine Outer.Modulation.resolvent hl hr (by linarith only [hD] : 1 ≤ D) ha hw.le
    (short_bound k a h.cube rfl hk hD) ?_ ?_
  · have hb : ‖a.bare z‖ ≤ q.setup.potential/s.startTime := by
      rw [Contact.bare,norm_neg]
      exact h.bounded hj.le (restore W z)
    have hs := smooth_local k (b := b) hk hw hu le_rfl hb (fun i f hf => by
      have hh := h.face_inside hj z hw.le (Real.sqrt_le_sqrt hi.before) (b.center i) f hf
      rw [Contact.bare,ContinuousLinearMap.neg_apply]
      simpa only [neg_one_smul] using hh.smul (-1))
    exact ⟨hs.zero.trans hc,hs.one.trans (mul_le_mul_of_nonneg_left hc hw.le),
      hs.two.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))⟩
  · rw [mul_comm D]
    exact (a.solve z).choose_spec.2.trans ((div_eq_mul_inv _ _).trans_le
      (mul_le_mul_of_nonneg_left hβ ha.le))

def liftCost (j : ℕ) (R t : ℝ) :=
  4*(400*(prefactor s t)^9*t*(h.startCost+j*layerCharge s t R))

theorem square_bound (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hr : 0 ≤ R) (ha : h.Activation j R) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    let C := h.liftCost j R a.S
    Majorized (ν₁) (Shot.deltaC (Shot.waveSquare a) k) (4*a.S*C*(2+C)) := by
  intro a C
  have ht := a.positive
  have hp : 0 ≤ prefactor s a.S := le_trans (by norm_num) (prefactor_le s ht).1
  have hn (l : I) (hl : squareSum (periodicFrequency 1 l) ≤ 128) :
      Shot.ShiftTests (ν₁) (Shot.liftOp a) l (Real.sqrt a.S) C :=
    Shot.lift_tested a (by positivity) (h.bare_tests hj.le hy hr ha hi l hl)
      (h.green_shifts hj hy (-l) (negative_small l hl)) (Real.sqrt_nonneg _)
  have he := Shot.square_tested a (Real.sqrt_nonneg _) (hn k hk) (hn _ (negative_small _ hk))
  rwa [Real.sq_sqrt ht.le] at he

end Room
end Gauge
end Critical.Shield.Method.Vary
