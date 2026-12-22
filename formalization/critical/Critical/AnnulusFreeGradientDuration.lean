import Critical.AnnulusFreeGradientNormalPulse
import Critical.AnnulusFreeGradientRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientDurationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel Shot
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2


variable {k : ℕ} {t : ℝ} {x : State}

theorem face_before_end (hB : 0 < B) (ht : t ≤ -β*A) (he : k = s.grid.firstFace t) :
    s.grid.logPoint k < -β*A := by
  by_cases hk : k = 0
  · have hd : 1 ≤ 8*(2+1+B+1) := by linarith only [hB]
    have ha := zero_lt_one.trans_le hd
    rw [hk,Mesh.logPoint,min_eq_left (Nat.zero_le _),Real.log_sqrt (s.grid.pos 0).le,
      s.grid.start,micro,record_length,Real.log_div (Real.exp_pos _).ne' ha.ne',Real.log_exp]
    have hh : β*A ≤ A := mul_le_of_le_one_left s.pos.le q.short
    have hl : A < (⌊A⌋₊:ℝ)+1 := Nat.lt_floor_add_one A
    refine lt_of_le_of_lt
      (div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg hd)) (by norm_num)) ?_
    rw [show -(2:ℝ)*((⌊A⌋₊:ℝ)+1)/2 = -((⌊A⌋₊:ℝ)+1) by ring,neg_mul]
    exact neg_lt_neg (hh.trans_lt hl)
  refine lt_of_lt_of_le ?_ ht
  apply lt_of_not_ge
  intro h
  have hh : t ≤ s.grid.logPoint (k-1+1) := by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  have he' := s.grid.first_le hh
  omega

theorem pulse_scale (h : s.Room (-A,x,0)) (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)
    (hy : t ≤ -β*A) (he : k = s.grid.firstFace t) (ha : 1 ≤ β*A) :
    Real.exp t ≤ 1/2 ∧ (h.contact hk ht).S = (Real.exp t)^2 ∧
      Real.sqrt (s.grid.t k) ≤ Real.exp t ∧ k < s.grid.firstFace (-β*A)+1 := by
  have hz : Real.log (Real.sqrt (s.grid.t k)) ≤ t := by
    simpa only [Mesh.logPoint,min_eq_left hk] using ht.1
  have hl := (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (s.grid.pos _))).mp hz
  have hr : -β*A ≤ s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).ge
  have hs : s.grid.logPoint 0 ≤ -β*A :=
    (s.grid.logPoint_mono (Nat.zero_le _)).trans (ht.1.trans hy)
  refine ⟨?_,?_,hl,Nat.lt_succ_of_le (he.le.trans (s.grid.first_le
    (hy.trans (s.grid.first_spec hs hr).2.2)))⟩
  · have hx : 2 ≤ Real.exp (β*A) := by linarith only [ha,Real.add_one_le_exp (β*A)]
    refine (Real.exp_le_exp.mpr hy).trans ?_
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  · change Real.exp (- -t)^2 = _
    rw [neg_neg]

theorem pulse_strength (hx : Trajectory.Body.Safe β J A x) (hb : 64 ≤ A) :
    x.2.1 ≤ 1 ∧ 1 ≤ x.2.1 * A := by
  have ha : 0 < A := by linarith only [hb]
  have hl : 1 ≤ x.2.1 * Real.sqrt A :=
    (show (1:ℝ) ≤ Real.pi by linarith only [Real.two_le_pi]).trans hx.strength.1
  have hu : x.2.1 * Real.sqrt A ≤ 8 := hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have hg := nonneg_of_mul_nonneg_left (zero_le_one.trans hl) (Real.sqrt_pos.mpr ha)
  have he : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) ha.le).mpr (by norm_num;exact hb)
  have hs : Real.sqrt A ≤ A :=
    Real.sqrt_le_iff.mpr ⟨ha.le,le_self_pow₀ (by linarith only [hb]) (by decide)⟩
  exact ⟨le_of_mul_le_mul_right (by rw [one_mul]; exact hu.trans he) (Real.sqrt_pos.mpr ha),
    hl.trans (mul_le_mul_of_nonneg_left hs hg)⟩
end Room
end Gauge
end Critical.Shield.Method.Vary
