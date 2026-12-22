import Critical.AlarmBridgeSurface
import Critical.AlarmBridgeGrid

/-! Reconstruction and lifting on the common physical mass strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000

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

theorem Ridge.graph (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))
    (d : s.Motion f l r R κ C) (ho : l ≤ r)
    (hl : ∀ t ∈ Icc 0 1, (h.sweep hf hs).Edge (t,l) 1)
    (hu : ∀ t ∈ Icc 0 1, (h.sweep hf hs).Edge (t,r) (-1)) :
    ∃ (p : Surface (s.lifted f l r R A) l r) (c : ℝ → ℝ),
      (∃ H : ℝ≥0, LipschitzWith H c) ∧ ∀ t ∈ Icc (0:ℝ) 1,
        c t ∈ Ioo l r ∧ Reaches p.p t (c t) ∧ Interior (s.sample (f (t,c t))) P R 0 := by
  let p := h.surface hf hs d ho hl hu
  obtain ⟨c,hc,he⟩ := p.lift
  refine ⟨p,c,hc,fun t ht => ?_⟩
  obtain ⟨hi,hz,_⟩ := he t ht
  have hh := reached_zero p.p p.pos ht (Ioo_subset_Icc_self hi) hz
  change s.stopped R A (f (t,clamp l r (c t))) = 0 at hh
  rw [clamp_id (Ioo_subset_Icc_self hi)] at hh
  refine ⟨hi,hz,?_⟩
  have hm := hs (t,c t) ⟨ht,Ioo_subset_Icc_self hi⟩
  rw [← hh]
  exact retained (s.valid hm) h.positive h.gap (h.radial _ hm)
    (show |s.stopped R A (f (t,c t))| ≤ R by rw [hh,abs_zero]; exact h.positive.le)

def low (N M : ℝ) := 1-Link.width M N
def high (N M : ℝ) := 1+Link.width M N

variable {T D₀ : ℝ} {p z : Record.Box}

structure Region (s : Gauge W φ m B N) (J R A D₀ T : ℝ) : Prop where
  ridge : s.Ridge J R A
  range : Link.Window D₀ T N
  price : 0 ≤ massPrice φ B R
  wide : massPrice φ B R*(2*Real.pi)^2 < T
  inside : T < J
  small : β ≤ 1
  large : 2*(φ.radius+3) < Real.exp N

namespace Region

theorem positive (w : s.Region J R A D₀ T) : 0 < T :=
  (mul_nonneg w.price (sq_nonneg _)).trans_lt w.wide

theorem order (w : s.Region J R A D₀ T) : low N T ≤ high N T := by
  have hp := Link.width_pos w.positive s.pos
  unfold low high
  linarith only [hp]

end Region

variable {v : Gauge W φ m B (scale j)}

theorem Region.select (w : v.Region J R A D₀ T) (a : Ends β D₀ j p z)
    (d : v.Motion (curve j p z) (low (scale j) T) (high (scale j) T) R κ C) :
    ∃ (u : Surface (v.lifted (curve j p z) (low (scale j) T) (high (scale j) T) R A)
        (low (scale j) T) (high (scale j) T)) (c : ℝ → ℝ),
      (∃ H : ℝ≥0, LipschitzWith H c) ∧ ∀ t ∈ Icc (0:ℝ) 1,
        c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧ Reaches u.p t (c t) ∧
        Interior (v.sample (curve j p z (t,c t))) P R 0 := by
  have hp := width_pos w.positive v.pos
  have hs := a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect (low (scale j) T) (high (scale j) T)) (fun _ hz => hz.1)
  apply w.ridge.graph hc hs d w.order
  · intro t ht
    have hh : (t,low (scale j) T) ∈ Rect (low (scale j) T) (high (scale j) T) :=
      ⟨ht,left_mem_Icc.mpr w.order⟩
    refine w.ridge.edge hc hs w.large hh abs_one ?_ ?_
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
    refine w.ridge.edge hc hs w.large hh (by norm_num : |(-1:ℝ)| = 1) ?_ ?_
    · change -1 * (-(1+Link.width T (scale j)-1)) = |1+Link.width T (scale j)-1|
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hsize := Link.wide (hs _ hh).strength v.pos w.price w.wide
      exact hsize.trans_eq (show Link.width T (scale j) = |1+Link.width T (scale j)-1| by
        rw [abs_of_nonneg (by linarith)]
        ring)

end Gauge
end Critical.Shield.Method.Vary

