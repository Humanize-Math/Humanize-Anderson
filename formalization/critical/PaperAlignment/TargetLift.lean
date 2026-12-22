import PaperAlignment.SecantChained
import Critical.AlarmBridgeLevel

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall

variable {u : ℝ}

def TargetTrack (v : Gauge W φ m B L) (J R T u : ℝ) (p z : State) (c : ℝ → ℝ) : Prop :=
  (∃ h : ℝ≥0, LipschitzWith h c) ∧
  ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low L T) (high L T) ∧
    Trajectory.Body.Safe β J L (Chord.atMass p z (t,c t)) ∧
    Interior (v.sample (Chord.atMass p z (t,c t))) P R u

theorem Region.chord_level {κ C : ℝ} (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (d : v.Motion (Chord.atMass p z) (low L T) (high L T) R κ C) (hu : |u| < R) :
    ∃ c : ℝ → ℝ, v.TargetTrack J R T u p z c ∧
      ∀ t ∈ Icc (0:ℝ) 1, v.stopped R A (Chord.atMass p z (t,c t)) = u ∧
        ∀ y ∈ Icc (low L T) (high L T), v.stopped R A (Chord.atMass p z (t,y)) = u → y = c t := by
  have hp := width_pos w.positive v.pos
  have hs := a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect (low L T) (high L T)) (fun _ hz => hz.1)
  have hlo : ∀ t ∈ Icc (0:ℝ) 1,
      R < 1 * v.stopped R A (Chord.atMass p z (t,low L T)) := by
    intro t ht
    have hh : (t,low L T) ∈ Rect (low L T) (high L T) :=
      ⟨ht,left_mem_Icc.mpr w.order⟩
    refine w.ridge.large_edge hc hs w.large hh abs_one ?_ ?_
    · change 1 * (-(1-Link.width T L-1)) = |1-Link.width T L-1|
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T L = |1-Link.width T L-1| by
        rw [abs_of_nonpos (by linarith)]
        ring)
  have hhi : ∀ t ∈ Icc (0:ℝ) 1,
      R < -1 * v.stopped R A (Chord.atMass p z (t,high L T)) := by
    intro t ht
    have hh : (t,high L T) ∈ Rect (low L T) (high L T) :=
      ⟨ht,right_mem_Icc.mpr w.order⟩
    refine w.ridge.large_edge hc hs w.large hh (by norm_num : |(-1:ℝ)| = 1) ?_ ?_
    · change -1 * (-(1+Link.width T L-1)) = |1+Link.width T L-1|
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T L = |1+Link.width T L-1| by
        rw [abs_of_nonneg (by linarith)]
        ring)

  obtain ⟨c,hc',h⟩ := w.ridge.level hc hs d w.order hu hlo hhi
  refine ⟨c,⟨hc',?_⟩,fun t ht => (h t ht).2.2⟩
  intro t ht
  obtain ⟨hm,hi,_⟩ := h t ht
  exact ⟨hm,hs (t,c t) ⟨ht,Ioo_subset_Icc_self hm⟩,hi⟩

end Gauge
end Critical.Shield.Method.Vary
