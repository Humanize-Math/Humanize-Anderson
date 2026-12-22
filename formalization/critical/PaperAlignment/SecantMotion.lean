import PaperAlignment.SecantSmooth
import PaperAlignment.SecantWindow
import Critical.AlarmBridgeField

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem terminal_chord (v : Gauge W φ m B L)
    (h : Chord.Ends β D₀ L p z) (w : Window D₀ T L) (hb : β ≤ 1)
    (hs : ∀ a ∈ Rect l r, Trajectory.Body.Safe β J L (Chord.atMass p z a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc l r,
      |v.terminalTest (Chord.atMass p z) t c - v.terminalTest (Chord.atMass p z) u c| ≤ C * |t-u| := by
  obtain ⟨K,hK,h₁⟩ := v.terminal_pair J
  obtain ⟨A,hA,h₂⟩ := h.joint_lip w hb
  refine ⟨K*A,mul_nonneg hK hA,?_⟩
  intro t ht u hu c hc
  obtain ⟨hg,hq,hG⟩ := h₂ t ht u hu c
  rw [mul_assoc]
  exact h₁ _ _ (hs (t,c) ⟨ht,hc⟩) (hs (u,c) ⟨hu,hc⟩) rfl
    (mul_nonneg hA (abs_nonneg _)) hg hq hG

def ChordFiltered (v : Gauge W φ m B L) (norms : Collar.normalized m)
    (J R T : ℝ) (p z : State) : Prop :=
  let f := Chord.atMass p z
  let l := low L T
  ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l (high L T) →
    Interior (v.sample (f (t,c))) P R (v.terminalTest f t c) →
    |v.terminalTest f t c| < R →
    ∀ hx : Trajectory.Body.Safe β J L (f (t,l)), v.feedback norms (f (t,l)) hx c

theorem Region.chord_filtered (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (ha : 5*R ≤ A) {norms : Collar.normalized m} (hr : v.Responds norms J R) :
    v.ChordFiltered norms J R T p z := by
  let g := Chord.atMass p z
  let l := low L T
  let r := high L T
  have hs : ∀ x ∈ Rect l r, Trajectory.Body.Safe β J L (g x) :=
    a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect l r) (fun _ hz => hz.1)
  intro t ht
  apply Filter.Eventually.of_forall
  intro c hi he hu hx
  refine hr hx ?_
  filter_upwards [w.ridge.nearby ha hc hs ht hi he hu] with u hu'
  exact ⟨hs (t,u) ⟨ht,Ioo_subset_Icc_self hu'.1⟩,hu'.2⟩

theorem Region.chord_motion (w : v.Region J R A D₀ T) (a : Chord.Ends β D₀ L p z)
    (norms : Collar.normalized m) (h : v.ChordFiltered norms J R T p z) :
    ∃ κ C, v.Motion (Chord.atMass p z) (low L T) (high L T) R κ C := by
  have hs : ∀ x ∈ Rect (low L T) (high L T),
      Trajectory.Body.Safe β J L (Chord.atMass p z x) :=
    a.safe w.range w.small w.positive w.inside
  obtain ⟨C,hC,hc⟩ := v.terminal_chord a w.range w.small hs
  refine ⟨_,C,v.mass_motion norms w.order hs (fun _ _ => rfl) w.ridge.positive
    w.budget.1 w.budget.2 hC hc ?_⟩
  intro t ht
  filter_upwards [h t ht] with c hh hi hb h₀
  exact hh hi hb h₀ _


end Gauge
end Critical.Shield.Method.Vary
