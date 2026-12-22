import Critical.TangentFlowPulsePrice
import PaperAlignment.PowerMicroReflect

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
open Alarm.OffBall.Source.Scan
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
variable [HeatRatio]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

omit [HeatRatio] in
theorem pressure_cap :
    ∀ᶠ A in atTop, Arc.Scale.price A (2*orderAt A) ≤ 1 := by
  filter_upwards [low_price,(tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 7/16)).eventually (eventually_ge_atTop (3:ℝ)),
    eventually_gt_atTop (0:ℝ)] with A he hc ha
  refine he.trans ?_
  rw [neg_div,Real.rpow_neg ha.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact hc

theorem post_entries {a : Course (Space Ω) m}
    (ho : AdmissibleRecord W φ q m 2 B J a) (hmv : MovingProbes m)
    (hj : j < a.r.k) (ht : t = a.r.logPoint (j+1))
    (hr : ∀ i, i ≤ a.r.k → t ∈ a.r.arc i → ∀ z f, unitTorusL2Conjugation (courseField a i t z f) =
      courseField a i t z (unitTorusL2Conjugation f))
    {n : ℕ} (hn : 0 < n) (ha : 1 ≤ A)
    (hs : Arc.Scale.price A n ≤ 1) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : LowerSlot (supply P) (PointCut.pulseField a j)
      (Real.exp (a.r.logPoint (j+1))) A D heatRatio 8)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ = radiusTime t*heatRatio)
    (hV : Arc.Entries (supply P) n hσ (Real.exp t) (courseField a j t) (C*Arc.Scale.price A n)) :
    Arc.Entries (supply P) n hσ (Real.exp t) (courseField a (j+1) t)
      ((4*(C+D))*Arc.Scale.price A n) := by
  subst t
  let t := a.r.logPoint (j+1)
  have h₀ := (ho.control_stationary hmv hj (a.r.arc_left (j+1))).1.meas
  have h₁ := (ho.control_stationary hmv hj.le (a.r.arc_right j)).1.meas
  have hm : ∀ f, Measurable fun z => PointCut.pulseField a j z f :=
    fun f => (h₀ f).sub (h₁ f)
  have hre : ∀ z f, unitTorusL2Conjugation (PointCut.pulseField a j z f) =
      PointCut.pulseField a j z (unitTorusL2Conjugation f) := by
    intro z f
    simp only [PointCut.pulseField,ContinuousLinearMap.sub_apply,map_sub,
      hr _ hj (a.r.arc_left _),hr _ hj.le (a.r.arc_right j)]
  have he : σ = Real.exp t^2*heatRatio := hσ'
  have hu := hl hσ ((mul_comm _ _).trans he.symm).le
    (by rw [he];exact (mul_le_mul_of_nonneg_left (heatRatio_le.trans (by norm_num : (1:ℝ)/32 ≤ 1/4))
      (sq_nonneg _)).trans_eq (by ring))
  have hJ := Arc.of_point (Real.exp_pos _) ha hD hm hre hu hn hs
  have hP := (Arc.Scale.pos ha n).le
  have hu' := hV.add hJ (Real.exp_pos _) hn (mul_nonneg hC hP) (mul_nonneg hD hP)
    h₀ (fun z => by unfold PointCut.pulseField; change courseField a (j+1) (a.r.logPoint (j+1)) z = _; abel)
  rw [mul_assoc,add_mul]
  exact hu'
end Critical.Shield.Method.Vary.Gauge.Room
end
