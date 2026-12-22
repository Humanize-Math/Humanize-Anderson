import PaperAlignment.SecantMotion
import Critical.RingsResponse
import FixedMass.Talenti

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

theorem Region.chord_select {κ C : ℝ} (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (d : v.Motion (Chord.atMass p z) (low L T) (high L T) R κ C) :
    ∃ (u : Surface (v.lifted (Chord.atMass p z) (low L T) (high L T) R A)
        (low L T) (high L T)) (c : ℝ → ℝ),
      (∃ H : ℝ≥0, LipschitzWith H c) ∧ ∀ t ∈ Icc (0:ℝ) 1,
        c t ∈ Ioo (low L T) (high L T) ∧ Reaches u.p t (c t) ∧
        Interior (v.sample (Chord.atMass p z (t,c t))) P R 0 := by
  have hp := width_pos w.positive v.pos
  have hs := a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect (low L T) (high L T)) (fun _ hz => hz.1)
  apply w.ridge.graph hc hs d w.order
  · intro t ht
    have hh : (t,low L T) ∈ Rect (low L T) (high L T) :=
      ⟨ht,left_mem_Icc.mpr w.order⟩
    refine w.ridge.edge hc hs w.large hh abs_one ?_ ?_
    · change 1 * (-(1-Link.width T L-1)) = |1-Link.width T L-1|
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T L = |1-Link.width T L-1| by
        rw [abs_of_nonpos (by linarith)]
        ring)
  · intro t ht
    have hh : (t,high L T) ∈ Rect (low L T) (high L T) :=
      ⟨ht,right_mem_Icc.mpr w.order⟩
    refine w.ridge.edge hc hs w.large hh (by norm_num : |(-1:ℝ)| = 1) ?_ ?_
    · change -1 * (-(1+Link.width T L-1)) = |1+Link.width T L-1|
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T L = |1+Link.width T L-1| by
        rw [abs_of_nonneg (by linarith)]
        ring)


structure ChordStrip (v : Gauge W φ m B L) (J R A T : ℝ) : Prop where
  region : v.Region J R A (Chord.allowance L) T
  narrow : 32*Chord.allowance L ≤ L
  motion : ∀ {p z : State}, Chord.Ends β (Chord.allowance L) L p z →
    ∃ κ C, v.Motion (Chord.atMass p z) (low L T) (high L T) R κ C

theorem chord_strips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ,
      ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T := by
  filter_upwards [response W φ m d norms hh hb hδ hu
    FixedMass.talenti_sharp_sobolev_four hc hc',eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht
  filter_upwards [hR,eventually_gt_atTop T] with J ⟨A,h₀,hA⟩ hJ
  refine ⟨A,?_⟩
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  filter_upwards [hA,he,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop T] with L hl he hn hT
  intro v
  obtain ⟨hw,h₁⟩ := Chord.large_window hn hT
  have hp : 0 ≤ massPrice φ B R := by unfold massPrice massLimit; positivity
  have w : v.Region J R A (Chord.allowance L) T :=
    ⟨(hl v).1,hw,hp,ht,hJ,by linarith only [hu],he⟩
  exact ⟨w,h₁,fun a => w.chord_motion a norms (w.chord_filtered a h₀ (hl v).2)⟩

end Gauge
end Critical.Shield.Method.Vary
