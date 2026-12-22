import Critical.PivotAfter
import Critical.FixedTrackNear
import Critical.TransitFreezeDiscount
import Critical.TransitFreezeRays

/-! The terminal law is tested on the original noise at the center.
The relative neighborhood and the error for the exceptional event
are uniform over all controlled probes and admissible test scales. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotTracksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



open RealAxis (Controlled)

namespace Gauge

def TailStill (s : Gauge W φ m B A) (w : Input) (v : State) (N R D : ℝ) : Prop :=
  ∀ Z, N ∈ Icc Z (2*Z) → ∀ p : s.Shot (-Critical.Budget.a*Z),
    s.BeforeShot w (-Critical.Budget.a*Z) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-Critical.Budget.a*Z)) (crudePrice m) →
      ∃ (U : (ℕ → Ω) → UnitTorusOperator) (u : ℝ),
        p.Points h (direction v) U (u*D) ∧ 0 ≤ u ∧ u ≤ Real.exp (A/32) ∧
        ∀ f, Controlled Z f → ∃ data : Shot.MotionData s U,
          data.Read (p.stillObserved (Lens.dampRate Z) f w) (p.stillGradient h (Lens.dampRate Z) f)

theorem before_still {Z : ℝ} (hb : β ≤ 1/100000000) (hN : 0 < N)
    (hc : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (hz : N ∈ Icc Z (2*Z)) :
    s.BeforeShot w (-Critical.Budget.a*Z) (2*R) := by
  obtain ⟨u,⟨L,hu⟩,hf⟩ := (hs.2.and_eventually
    ((s.before_center hc hN he ha hs.2).filter_mono nhdsWithin_le_nhds)).exists
  have ht : -Critical.Budget.a*Z ≤ -β*L := by
    unfold Critical.Budget.a
    linarith only [mul_le_mul_of_nonneg_right hb hN.le,
      mul_le_mul_of_nonneg_left hu.short q.beta.le,hN,hz.2]
  exact fun j hj t h hy => hf L hu j hj t h (hy.trans_le ht)

def StillControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) : Prop :=
  ∀ {n : ℕ} {A : ℝ} {w : Input} {s : Gauge W φ m B A} {v : State} {D : ℝ},
    ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    (∀ᶠ u in 𝓝 w, s.Room u) → ‖direction v‖ ≤ Real.exp (8*A) → s.TailStill w v N R D →
    (∀ {Z u : ℝ}, N ∈ Icc Z (2*Z) → 0 ≤ u → u ≤ Real.exp (A/32) →
      0 ≤ u*D ∧ u*D ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*Z)/4)) →
    ∀ᶠ u in 𝓝[stateBox n] w, StillDirections W φ m B J R N C α n u v

theorem still_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C α : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2))
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → StillControl W φ m B J R N C α := by
  filter_upwards [still_near W φ m J R hb hc,still_tracks W φ m B J R hb hc,
    point_still W φ m B hb,eventually_gt_atTop (0:ℝ)] with N hnear htracks hpoint hN hcov
  intro n A w s v D hs he ha hw hv ht hbound
  have hn : N ≤ A := (le_max_left _ _).trans ha.ge
  have hm : A ≤ 2*N :=
    (ha.le.trans hs.2.bottom).trans (hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  refine Filter.Eventually.mono (hnear hcov hs he ha hw hC hα hv ?_)
    (fun _ hu => htracks hcov hC hα hu)
  intro Z hz p h hbad f hf
  obtain ⟨U,u,hp,h₁,h₂,hr⟩ := ht Z hz p (before_still hb hN hcov hs he ha hz) h
    (still_exclusion hb hz hcov hs he ha hw h)
  obtain ⟨data,hread⟩ := hr f hf
  obtain ⟨hd,hD⟩ := hbound hz h₁ h₂
  exact hpoint p h hC hα hn hm hz hw hv hbad hd hD hp data hf hread

end Gauge
end Critical.Shield.Method.Vary
