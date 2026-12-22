import Critical.AnnulusHistory
import Critical.AlarmLoose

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
open VaryMatrix

open private clip_score from Critical.MeterScores
variable {Z : Type} [MeasurableSpace Z]

theorem micro_above (b : Sample Z) (a : RealAxis.HeatSymbol) (u v : Z) {δ η : ℝ}
    (ht : 0 < t) (hη : 0 ≤ η) (h : t*‖b.V u - b.V v‖ ≤ η*δ)
    (hl : Screen.Lower a (Screen.form (b.A v)) t δ) :
    Above a (b.A u) a (b.A v) t η := by
  intro f
  have hh : ‖b.V u - b.V v‖ ≤ η*(δ/t) := by
    rw [← mul_div_assoc,le_div_iff₀' ht]
    exact h
  have hw := (abs_le.mp (Local.quad_bound (b.V u-b.V v) (f : UnitTorusL2))).2
  rw [Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re] at hw
  have he := hw.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (hl f) hη)))
  rw [Screen.level,Screen.form,Sample.apply,inner_add_left,Complex.add_re] at he
  rw [Screen.level,Screen.level,Screen.form,Screen.form,Sample.apply,Sample.apply,inner_add_left,
    inner_add_left,Complex.add_re,Complex.add_re]
  linarith only [he]

def gateWidth (m : Method q.setup) : ℝ :=
  min (1/6) (2/(m.H+1)) * (10*q.setup.δ)

theorem gateWidth_pos (m : Method q.setup) : 0 < gateWidth m := by
  unfold gateWidth
  have := m.pos
  have := q.setup.pos
  positivity

theorem alarm_relax (a : Alarm.Site Z m) {u v : Z}
    (h : a.r.t (a.j+1)*‖a.b.V v - a.b.V u‖ ≤ gateWidth m)
    (hu : Screen.Lower a.a (Screen.form (a.b.A u)) (a.r.t (a.j+1)) (10*q.setup.δ))
    (hv : Screen.Lower a.a (Screen.form (a.b.A v)) (a.r.t (a.j+1)) (10*q.setup.δ))
    (hx : u ∈ a.event) : v ∈ a.relaxed := by
  let η := min (1/6) (2/(m.H+1))
  have hM := m.pos
  have hη : 0 ≤ η := by unfold η; positivity
  have ht := a.r.pos (a.j+1)
  have he := micro_above a.b a.a v u ht hη h hu
  let w := Real.sqrt (a.r.t (a.j+1))
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  obtain ⟨y,hy,h₀⟩ := hx
  refine ⟨y,hy,?_⟩
  rcases h₀ with h₁|h₂
  · left
    let F z i := Local.reading a.a (a.b.A z) (a.r.t (a.j+1))
      (testing (m.C*⌊a.i.length⌋₊*w) y) ((m.probes w).p i y)
    have hc := clip_score (F u) (F v) m.pos hη
      (fun i => he.relative ht hd hη hv _ _)
    change m.H < score (F u) at h₁
    change m.H-2 ≤ score (F v)
    rw [min_eq_right h₁.le] at hc
    have hh : η*(m.H+1) ≤ 2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hc,hh,min_le_left (score (F v)) m.H]
  · right
    refine (he.rayleigh ht hη hv _ _).trans
      ((mul_le_mul_of_nonneg_left h₂.le (by positivity)).trans ?_)
    have hh : η ≤ 1/6 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_right hh hd.le]

end Critical.Shield.Method.Vary.Gauge.Room
end
