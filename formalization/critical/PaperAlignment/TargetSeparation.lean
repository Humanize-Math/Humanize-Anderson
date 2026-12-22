import PaperAlignment.MassRate
import PaperAlignment.TargetMass
import PaperAlignment.MassDisplacement
import Critical.AlarmBridgeLevel

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetSeparationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Region.chord_slope (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (norms : Collar.normalized m) (h : v.ChordFiltered norms J R T p z) :
    ∃ C, v.Motion (Chord.atMass p z) (low L T) (high L T) R (Gauge.massRate β L) C := by
  have hs : ∀ x ∈ Rect (low L T) (high L T),
      Trajectory.Body.Safe β J L (Chord.atMass p z x) :=
    a.safe w.range w.small w.positive w.inside
  obtain ⟨C,hC,hc⟩ := v.terminal_chord a w.range w.small hs
  refine ⟨C,v.mass_motion_scaled norms w.order hs (fun _ _ => rfl) w.ridge.positive
    w.budget.2 hC hc ?_⟩
  intro t ht
  filter_upwards [h t ht] with c hh hi hb h₀
  exact hh hi hb h₀ _

theorem Region.chord_separation {κ C : ℝ} (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (d : v.Motion (Chord.atMass p z) (low L T) (high L T) R κ C) 
    {t x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioo (low L T) (high L T))
    (hy : y ∈ Ioo (low L T) (high L T))
    (hu : |v.stopped R A (Chord.atMass p z (t,x))| < R)
    (hv : |v.stopped R A (Chord.atMass p z (t,y))| < R) :
    κ * |x-y| ≤ |v.stopped R A (Chord.atMass p z (t,x)) - v.stopped R A (Chord.atMass p z (t,y))| := by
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

  have h := w.ridge.estimate hc hs d
  exact TerminalEstimate.terminal_displacement
    (F:=fun s c => v.stopped R A (Chord.atMass p z (s,c))) h
    (by simpa only [one_mul] using hlo)
    (by intro s hs'; linarith only [hhi s hs']) ht hx hy hu hv

end Gauge
end Critical.Shield.Method.Vary
