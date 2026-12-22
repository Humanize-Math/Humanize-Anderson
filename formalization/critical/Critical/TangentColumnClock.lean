import Critical.TangentColumnMicro
import Critical.RollingFirst
import Critical.BornHistory

/-! Frequency-adapted cut on a rolling mesh, including its initial cell. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnClockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



open Cubic.Warm


def restartFee (B : ℝ) := 8*((2+1)+B+1)*Real.exp 2

theorem restart_le (hB : 0 < B) : 1 ≤ restartFee B := by
  exact one_le_mul_of_one_le_of_one_le (by linarith only [hB])
    (Real.one_le_exp_iff.mpr (by norm_num))

private theorem radius_log_order {x t : ℝ} (h : radiusTime x ≤ radiusTime t) :
    x ≤ t := Real.exp_le_exp.mp
  ((sq_le_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp h)

private theorem micro_radius (s : Gauge W φ m B A) :
    radiusTime (s.grid.logPoint 0) = s.grid.t 0 := by
  rw [radiusTime,Mesh.logPoint,Nat.zero_min,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
    Real.sq_sqrt (s.grid.pos _).le]

theorem cut_plane (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hl : -A ≤ y) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ (i : ℕ) (t : ℝ), i ≤ j ∧ t ∈ s.grid.arc i ∧ t ≤ y ∧
      (radiusTime t = radiusTime y ∨ 1/radiusTime t ≤ ρ*restartFee B) ∧
      ((-A ≤ t ∧ radiusTime t*ρ ≤ 1) ∨ (i = 0 ∧ radiusTime t = s.grid.t 0)) := by
  by_cases hu : radiusTime y*ρ ≤ 1
  · exact ⟨j,y,le_rfl,hy,le_rfl,.inl rfl,.inl ⟨hl,hu⟩⟩
  have hd := (s.start 0).hb
  have hc : radiusTime (s.grid.logPoint 0) ≤ radiusTime (-A) := by
    have hu := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) hd (record s.pos 0).i
    rw [record_scale] at hu
    exact (micro_radius s).trans_le (s.grid.start.trans_le hu)
  by_cases hg : radiusTime (-A)*ρ ≤ 1
  · let t := Real.log (Real.sqrt (1/ρ))
    have ht : radiusTime t = 1/ρ := by
      unfold radiusTime t
      rw [Real.exp_log (by positivity),Real.sq_sqrt (by positivity)]
    have he : -A ≤ t := radius_log_order (((le_div_iff₀ hp).mpr hg).trans_eq ht.symm)
    have ht' : t ≤ y :=
      radius_log_order (ht.trans_le ((div_le_iff₀ hp).mpr (le_of_not_ge hu)))
    have hh := s.grid.first_spec ((radius_log_order hc).trans he)
      (ht'.trans (hy.2.trans (s.grid.logPoint_mono hj)))
    refine ⟨s.grid.firstFace t,t,s.grid.first_le (ht'.trans hy.2),hh.2,ht',.inr ?_,
      .inl ⟨he,?_⟩⟩
    · rw [ht,one_div,one_div,inv_inv]
      exact le_mul_of_one_le_right hp.le (restart_le hd)
    · rw [ht,div_mul_cancel₀ _ hp.ne']
  refine ⟨0,s.grid.logPoint 0,Nat.zero_le _,⟨le_rfl,s.grid.logPoint_mono (Nat.zero_le _)⟩,
    (radius_log_order hc).trans hl,.inr ?_,.inr ⟨rfl,micro_radius s⟩⟩
  have ht := Charge.micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hd (record s.pos 0).i
  rw [record_scale] at ht
  rw [micro_radius,s.grid.start]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (restart_le hd)))
  rw [div_le_iff₀ (sq_pos_of_pos (Real.exp_pos _)),mul_comm]
  exact le_of_not_ge hg

open Shot
theorem restart_price {Z : Type} [MeasurableSpace Z] {δ : ℝ}
    (a b : Contact Z δ) (k : I) (he : a.a = b.a) (hB : 0 < B)
    (h : b.S = a.S ∨ 1/b.S ≤ a.a.ω k * restartFee B) :
    shortAt a k / shortAt b k ≤ 1+restartFee B := by
  have hp := a.a.pos k
  have hh := zero_le_one.trans (restart_le hB)
  rcases h with h|h
  · have hs : shortAt b k = shortAt a k := by rw [shortAt,shortAt,he,h]
    rw [hs,div_self (short_pos _ _).ne']
    exact le_add_of_nonneg_right hh
  have hc : (shortAt b k)⁻¹ = b.a.ω k + correctionSymbol b.S (b.a.ω k) :=
    inv_eq_of_mul_eq_one_right (cutoffGreenSymbol_mul_regularized b.positive (b.a.pos k))
  have hl : shortAt a k*a.a.ω k ≤ 1 :=
    (cutoffGreenSymbol_mul_mass hp).trans_le (sub_le_self _ (freeHeatSymbol_pos _ _).le)
  have ht : correctionSymbol b.S (b.a.ω k) ≤ a.a.ω k*restartFee B :=
    (correctionSymbol_le_inv_time b.positive (b.a.pos k)).trans (by rwa [← one_div])
  rw [div_eq_mul_inv,hc,mul_add]
  conv_lhs => lhs;rw [← he]
  refine add_le_add hl ?_
  exact (mul_le_mul_of_nonneg_left ht (short_pos _ _).le).trans (by
    rw [← mul_assoc];exact mul_le_of_le_one_left hh hl)

end Room
end Gauge
end Critical.Shield.Method.Vary
