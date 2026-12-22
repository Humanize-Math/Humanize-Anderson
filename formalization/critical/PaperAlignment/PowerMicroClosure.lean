import PaperAlignment.PowerMicroPost
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
variable [HeatRatio]

theorem closed_entries {a : Course (Space Ω) m}
    (ho : AdmissibleRecord W φ q m 2 B J a) (hmv : MovingProbes m)
    (hj : j ≤ a.r.k) (ht : t ∈ a.r.arc j) (he : t ≤ a.r.logPoint a.r.k)
    (hw : a.r.logPoint 0 ≤ t-Real.log thermalSpan/2)
    (hr : ∀ i, i ≤ a.r.k → t ∈ a.r.arc i → ∀ z f, unitTorusL2Conjugation (courseField a i t z f) =
      courseField a i t z (unitTorusL2Conjugation f))
    {n : ℕ} (hn : 0 < n) (ha : 1 ≤ A)
    (hs : Arc.Scale.price A n ≤ 1) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ i < a.r.k, LowerSlot (supply P) (PointCut.pulseField a i)
      (Real.exp (a.r.logPoint (i+1))) A D heatRatio 8)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ = radiusTime t*heatRatio)
    (hV : ∀ i < a.r.k, t ∈ a.r.arc i →
      Arc.Entries (supply P) n hσ (Real.exp t) (courseField a i t) (C*Arc.Scale.price A n)) :
    Arc.Entries (supply P) n hσ (Real.exp t) (courseField a j t)
      ((4*(C+D))*Arc.Scale.price A n) := by
  rcases hj.eq_or_lt with hh | hh
  · have het : t = a.r.logPoint j := le_antisymm (he.trans_eq (by rw [hh])) ht.1
    cases j with
    | zero =>
      have hlog := Real.log_pos ((by norm_num : (1:ℝ) < 2).trans_le thermalSpan_two)
      linarith only [het,hlog,hw]
    | succ i =>
      have hi : i < a.r.k := hh.le
      have hpr : t ∈ a.r.arc i := by rw [het]; exact a.r.arc_right i
      exact post_entries ho hmv hi het hr hn ha hs hC hD (hl i hi) hσ hσ' (hV i hi hpr)
  · have hP := (Arc.Scale.pos ha n).le
    exact (hV j hh ht).mono (Real.exp_pos _) (mul_nonneg hC hP)
      (mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) hP)
end Critical.Shield.Method.Vary.Gauge.Room
end
