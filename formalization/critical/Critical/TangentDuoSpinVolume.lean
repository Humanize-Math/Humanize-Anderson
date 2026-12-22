import Critical.AnnulusEvenResponse
import Critical.SeedVolume

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinVolumeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000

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



namespace Shot

open Metric
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (μ₀) (μ₀)

theorem spin_cube_meas (r ℓ : ℝ) (x : UnitTorus) : MeasurableSet (cube r ℓ x) :=
  (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x)))
    (measurable_const (a:=r/2))).inter
    (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

private theorem torus_closed (x : UnitTorus) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    (μ₀) (closedBall x r) = ENNReal.ofReal ((2*r)^4) := by
  rw [volume_pi_closedBall x hr,ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)]
  simp only [AddCircle.volume_closedBall,min_eq_right (by linarith only [hu] : 2*r ≤ 1),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem spin_cube_volume {r ℓ : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hl : 0 ≤ ℓ) (ht : ℓ*r ≤ 1/2) (x : UnitTorus) :
    (π₀).real (cube r ℓ x) = r^8*(2*ℓ)^4 := by
  have he (y : UnitTorus) :
      (μ₀) (Prod.mk y ⁻¹' cube r ℓ x) = (ball x (r/2)).indicator
        (fun _ => ENNReal.ofReal ((2*(ℓ*r))^4)) y := by
    by_cases h : y ∈ ball x (r/2)
    · rw [indicator_of_mem h,← torus_closed y (mul_nonneg hl hr.le) ht]
      congr 1
      ext z
      exact ⟨fun hz => mem_closedBall.mpr ((dist_comm _ _).le.trans hz.2),
        fun hz => ⟨h,(dist_comm _ _).le.trans (mem_closedBall.mp hz)⟩⟩
    rw [indicator_of_not_mem h,show Prod.mk y ⁻¹' cube r ℓ x = ∅ from
      Set.ext fun _ => ⟨fun hz => False.elim (h hz.1),fun hz => False.elim hz⟩, measure_empty]
  rw [Measure.real,Measure.prod_apply (spin_cube_meas r ℓ x)]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*(ℓ*r))^4),← Measure.real,
    Seed.ball_small x (half_pos hr) (by linarith only [hu])]
  ring

theorem spin_cube_mono {r a ℓ : ℝ} (ha : a ≤ r) (hl : 0 ≤ ℓ) (x : UnitTorus) :
    cube a ℓ x ⊆ cube r ℓ x :=
  fun _ hz => ⟨hz.1.trans_le (by linarith only [ha]),
    hz.2.trans (mul_le_mul_of_nonneg_left ha hl)⟩

theorem spin_cube_ring {a r ℓ : ℝ} (ha : 0 < a) (har : a ≤ r) (hu : r ≤ 1)
    (hd : r-a ≤ r^2) (hl : 0 ≤ ℓ) (ht : ℓ*r ≤ 1/2) (x : UnitTorus) :
    (π₀).real (cube r ℓ x \ cube a ℓ x) ≤ 8*r*r^8*(2*ℓ)^4 := by
  have hr := ha.trans_le har
  rw [measureReal_diff (spin_cube_mono har hl x) (spin_cube_meas a ℓ x),
    spin_cube_volume hr hu hl ht,spin_cube_volume ha (har.trans hu) hl
      ((mul_le_mul_of_nonneg_left har hl).trans ht),← sub_mul]
  have hi : |r^8-a^8| ≤ |r-a| * (8:ℕ) * max |r| |a| ^ (8-1:ℕ) :=
    abs_pow_sub_pow_le _ _ _
  rw [abs_of_pos hr,abs_of_pos ha,max_eq_left har,abs_of_nonneg (sub_nonneg.mpr har)] at hi
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hi.trans ?_)) (by positivity)
  norm_num
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ r^7)).trans_eq (by ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
