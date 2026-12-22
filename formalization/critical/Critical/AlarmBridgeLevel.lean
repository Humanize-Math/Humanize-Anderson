import Critical.AlarmBridgeInterior
import Critical.RingsRegion

/-! Follow a prescribed nonzero stopped measurement along the line of
physical parameters. At the left endpoint uniqueness identifies the
starting mass, without a new choice of its representative. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmLevelLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link Secant.Mass
variable {A R l r κ C : ℝ} {f : ℝ × ℝ → State} {s}


variable {D₀ T : ℝ} {p z : Record.Box} {v : Gauge W φ m B (scale j)}

theorem Region.level (w : v.Region J R A D₀ T) (a : Ends β D₀ j p z)
    (d : v.Motion (curve j p z) (low (scale j) T) (high (scale j) T) R κ C)
    (hu : |u| < R) :
    ∃ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
        Interior (v.sample (curve j p z (t,c t))) P R u ∧
        v.stopped R A (curve j p z (t,c t)) = u ∧
        ∀ y ∈ Icc (low (scale j) T) (high (scale j) T),
          v.stopped R A (curve j p z (t,y)) = u → y = c t := by
  have hp := width_pos w.positive v.pos
  have hs := a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect (low (scale j) T) (high (scale j) T)) (fun _ hz => hz.1)
  apply w.ridge.level hc hs d w.order hu
  · intro t ht
    have hh : (t,low (scale j) T) ∈ Rect (low (scale j) T) (high (scale j) T) :=
      ⟨ht,left_mem_Icc.mpr w.order⟩
    refine w.ridge.large_edge hc hs w.large hh abs_one ?_ ?_
    · change 1 * (-(1-Link.width T (scale j)-1)) = |1-Link.width T (scale j)-1|
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T (scale j) = |1-Link.width T (scale j)-1| by
        rw [abs_of_nonpos (by linarith)]
        ring)
  · intro t ht
    have hh : (t,high (scale j) T) ∈ Rect (low (scale j) T) (high (scale j) T) :=
      ⟨ht,right_mem_Icc.mpr w.order⟩
    refine w.ridge.large_edge hc hs w.large hh (by norm_num : |(-1:ℝ)| = 1) ?_ ?_
    · change -1 * (-(1+Link.width T (scale j)-1)) = |1+Link.width T (scale j)-1|
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T (scale j) = |1+Link.width T (scale j)-1| by
        rw [abs_of_nonneg (by linarith)]
        ring)


theorem Transverse.level (h : v.Transverse J R A D₀ T) (a : Ends β D₀ j p z)
    (hu : |u| < R) {x : ℝ} (hx : x ∈ Icc (low (scale j) T) (high (scale j) T))
    (he : v.stopped R A (curve j p z (0,x)) = u) :
    ∃ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) ∧ c 0 = x ∧
      ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
        Interior (v.sample (curve j p z (t,c t))) P R u ∧
        v.stopped R A (curve j p z (t,c t)) = u := by
  obtain ⟨_,_,hd⟩ := h.2 a
  obtain ⟨c,hc,hh⟩ := h.1.level a hd hu
  exact ⟨c,hc,((hh 0 (left_mem_Icc.mpr zero_le_one)).2.2.2 x hx he).symm,
    fun t ht => ⟨(hh t ht).1,(hh t ht).2.1,(hh t ht).2.2.1⟩⟩

end Gauge
end Critical.Shield.Method.Vary
