import Critical.SpatialFourthRows
import Critical.AnnulusFreeGradientInsertion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


/-- The current insertion needs no neighbourhood-count estimate. -/
def visibleRadius (s : Gauge W φ m B A) (k i : ℕ) (r b : ℝ) :=
  if i+1 < k then (Real.sqrt (s.grid.t (i+1))) + r/b else r

theorem visible_positive (hr : 0 < r) (hb : 0 < b) :
    0 < visibleRadius s k i r b := by
  unfold visibleRadius
  split <;> positivity

theorem zone_meas (i : ℕ) (z : ℕ → Ω) : MeasurableSet (h.activeZone i z) :=
  (measurableSet_singleton (0:ℝ)).compl.preimage (h.frozenMask i z).continuous.measurable

theorem sparse_count (hk : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (i : ℕ) (x : UnitTorus) :
    (ν).real (h.activeZone i z ∩ Metric.ball x r) ≤
      256*(1+C)*(4*visibleRadius s k i r b)^4 := by
  have hp := Real.sqrt_pos.mpr (s.grid.pos (i+1))
  have hh (he : r ≤ visibleRadius s k i r b) :
      (ν).real (h.activeZone i z ∩ Metric.ball x r) ≤
        256*(1+C)*(4*visibleRadius s k i r b)^4 := by
    refine (measureReal_mono inter_subset_right).trans ((Seed.ball_upper x hr).trans ?_)
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith only [he,hr] : 2*r ≤ 4*visibleRadius s k i r b) 4).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  by_cases hi : i+1 < k
  swap
  · exact hh (by simp [visibleRadius,hi])
  by_cases hw : r ≤ (Real.sqrt (s.grid.t (i+1)))
  · apply hh
    simp only [visibleRadius,if_pos hi]
    exact hw.trans (le_add_of_nonneg_right (by positivity))
  let D := min (r/(Real.sqrt (s.grid.t (i+1)))) b
  have hd : 1 ≤ D := le_min ((one_le_div hp).mpr (le_of_not_ge hw)) hb
  have hd' := zero_lt_one.trans_le hd
  have hdw : D*(Real.sqrt (s.grid.t (i+1))) ≤ r := (le_div_iff₀ hp).mp (min_le_left _ _)
  have he : r/D ≤ visibleRadius s k i r b := by
    rw [visibleRadius,if_pos hi]
    unfold D
    rcases le_total (r/(Real.sqrt (s.grid.t (i+1)))) b with h'|h'
    · rw [min_eq_left h',div_div_eq_mul_div,mul_comm r, mul_div_cancel_right₀ _ hr.ne']
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h']
    exact le_add_of_nonneg_left hp.le
  let F := fun l => h.frozenMask l z
  have hD : D+2 ≤ b+2 := by linarith only [show D ≤ b from min_le_right _ _]
  have hn := ThinPrefix.local s.grid F hk ha hD hi
  have h₀ := (s.grid.tiles i).occupied _ hp hd' (hdw.trans hu) hc hr x hn
  have hs : h.activeZone i z ∩ Metric.ball x r ⊆
      {y | dist y x ≤ r ∧ markedCell s.grid F i ((s.grid.tiles i).label y)} :=
    fun y hy => ⟨(Metric.mem_ball.mp hy.2).le,y,rfl,hy.1⟩
  refine ((measureReal_mono hs).trans h₀).trans ?_
  rw [mul_div_assoc,← div_pow]
  refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) ?_ 4)
    (by positivity) (by positivity)
  have hR : D*(Real.sqrt (s.grid.t (i+1)))+(r+2*(Real.sqrt (s.grid.t (i+1)))) ≤ 4*r := by linarith only [hdw,hw]
  refine (div_le_div_of_nonneg_right hR hd'.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end Gauge.Room
end Critical.Shield.Method.Vary
