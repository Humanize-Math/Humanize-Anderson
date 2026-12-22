import Critical.AnnulusBallSandwich
import Critical.AnnulusPointPrice
import Critical.MeterOneStep
import Critical.TangentFlowWarmShot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeSandwichFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "Op" => UnitTorusOperator
local notation "Atom" => UnitTorus × UnitTorus

def sandwichPrice (β : ℝ) :=
  Reading.report_bound.choose * (4/β^2) * (8*(β+1))

theorem sandwichPrice_nonneg (hβ : 0 < β) : 0 ≤ sandwichPrice β := by
  have hc := Reading.report_bound.choose_spec.1
  unfold sandwichPrice
  positivity

theorem sandwich_size (s : Gauge W φ m B A)
    {Z : Type} [MeasurableSpace Z] (a : Contact Z β) (z : Z)
    (hu : a.S ≤ 1) (ht : s.startTime ≤ a.S)
    (hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime) (e : State) (D : Op) :
    ‖Shot.sandwich a z e D‖ ≤
      (4/β^2) * (8*(β+1)) * (s.reserve*‖e‖ + ‖D‖) := by
  have ha := a.positive
  have hβ := a.pos
  have h₀ := s.startTime_pos
  have hv := q.setup.bound
  have hs := s.reserve_pos
  have hk : ‖Trajectory.Body.kinetic e‖ ≤ ‖e‖ := (norm_snd_le e.2).trans (norm_snd_le e)
  have he : β + q.setup.potential/s.startTime*a.S + 1 ≤ (β+1)*(a.S*s.reserve) := by
    rw [reserve]
    field_simp
    rw [div_le_div_iff_of_pos_right h₀]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ β+1 by positivity),
      mul_nonneg hβ.le (mul_nonneg hv ha.le)]
  refine (Reading.short_sandwich a z hu hm e D).trans ?_
  have hd : a.S*‖D‖ ≤ 8*(β+1)*(a.S*‖D‖) :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hβ])
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))
      hk (norm_nonneg _) (by positivity)) hd)
      (by positivity : 0 ≤ (4/β^2)/a.S)).trans_eq ?_
  field_simp
  ring

/-- The factor of the observation time is retained for use in the
triangular recursion, uniformly over both grids. -/
theorem sandwich_report (s : Gauge W φ m B A)
    {Z : Type} [MeasurableSpace Z] (a : Contact Z β) (z : Z)
    (hu : a.S ≤ 1) (ht : s.startTime ≤ a.S)
    (hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime) (e : State) (D : Op) (p : Atom) :
    ‖Reading.report a.positive (Shot.sandwich a z e D) p‖ ≤
      sandwichPrice β * a.S * (s.reserve*‖e‖ + ‖D‖) := by
  refine (Reading.report_bound.choose_spec.2 a.positive hu _ p).trans ?_
  refine (mul_le_mul_of_nonneg_left (s.sandwich_size a z hu ht hm e D)
    (mul_nonneg Reading.report_bound.choose_spec.1 a.positive.le)).trans_eq ?_
  unfold sandwichPrice
  ring

theorem Room.sandwich_contact (h : s.Room w) {k : ℕ} (hk : k ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc k) (z : ℕ → Ω) (e : State) (D : Op) (p : Atom) :
    let a := h.contact hk ht
    ‖Reading.report a.positive (Shot.sandwich a z e D) p‖ ≤
      sandwichPrice β * a.S * (s.reserve*‖e‖ + ‖D‖) := by
  intro a
  exact s.sandwich_report a z (h.observation_time hk ht)
    ((s.grid.first k hk).trans (s.grid.onArc hk ht).before) (h.bounded hk (restore W z)) e D p

end Gauge
end Critical.Shield.Method.Vary
