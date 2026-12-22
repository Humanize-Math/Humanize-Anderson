import PaperAlignment.EarlierDensity

/-! Endpoint separation after deleting the middle link. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


variable {L : ℝ}


variable {p z : PT} {m₀ : ℝ}

theorem coeff_decay (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (f g : H) (h : m₀*r ≤ dist z.1 p.1 + dist z.2 p.2) :
    ‖coeff f g z‖ ≤ Real.exp (-(κ/3*m₀))*density p r κ f g z := by
  let a := screeningDistanceWeight p.1 r (κ/2) z.1
  let b := screeningDistanceWeight p.2 r (κ/2) z.2
  have ha : κ/2/r*(2*dist z.1 p.1/3) ≤ a :=
    (screeningDistanceWeight_bounds p.1 z.1 hr hu (half_pos hk).le).1
  have hb : κ/2/r*(2*dist z.2 p.2/3) ≤ b :=
    (screeningDistanceWeight_bounds p.2 z.2 hr hu (half_pos hk).le).1
  have hh : κ/3*m₀ ≤ a+b := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h (show 0 ≤ κ/3/r by positivity)).trans ?_)
    · field_simp; ring
    refine le_trans (le_of_eq ?_) (add_le_add ha hb)
    ring
  have he : 1 ≤ Real.exp (-(κ/3*m₀))*Real.exp a*Real.exp b := by
    rw [←Real.exp_add,←Real.exp_add,Real.one_le_exp_iff]
    linarith only [hh]
  rw [coeff,norm_mul,norm_star]
  refine (le_mul_of_one_le_left (by positivity) he).trans_eq ?_
  unfold density legDensity a b
  ring

theorem coeff_gap (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) (f g : H)
    (h : m₀*r ≤ dist p.1 p.2) :
    m₀*r/2 ≤ dist z.1 z.2 ∨
      ‖coeff f g z‖ ≤ Real.exp (-(κ/6*m₀))*density p r κ f g z := by
  rcases le_or_gt (m₀*r/2) (dist z.1 z.2) with hh|hh
  · exact .inl hh
  right
  have ht := dist_triangle p.1 z.1 p.2
  rw [dist_comm p.1 z.1] at ht
  rw [show κ/6*m₀ = κ/3*(m₀/2) by ring]
  exact coeff_decay hr hu hk f g (by linarith only [ht,h,hh,dist_triangle z.1 z.2 p.2])

theorem coeff_unit (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) (f g : H) (p z : PT) :
    ‖coeff f g z‖ ≤ density p r κ f g z := by
  simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul] using
    coeff_decay (m₀:=0) (p:=p) (z:=z) hr hu hk f g
      (by rw [zero_mul]; exact add_nonneg dist_nonneg dist_nonneg)

#print axioms coeff_gap
end Gauge.Board
end Critical.Shield.Method.Vary