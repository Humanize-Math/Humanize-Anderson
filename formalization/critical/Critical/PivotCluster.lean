import Critical.ScoreFocused
import Critical.StripLoose

/-! Limit points of the moving measurement window satisfy the
closed physical constraints, including the clock bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotClusterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def NearSite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) (w : Input) : Prop :=
  ∃ᶠ u in 𝓝[stateBox n] w, ∃ L, Site W φ m B J R N L n u

namespace NearSite
variable (h : NearSite W φ m B J R N n w)
include h

theorem limit {f g : Input → ℝ} (hf : ContinuousAt f w) (hg : ContinuousAt g w)
    (ht : ∀ {u L}, Site W φ m B J R N L n u → f u ≤ g u) : f w ≤ g w := by
  by_contra! h'
  have hu : ∀ᶠ u in 𝓝[stateBox n] w, g u < f u :=
    (hg.eventually_lt hf h').filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨L,hs⟩,hv⟩ := (h.and_eventually hu).exists
  exact (not_le.mpr hv) (ht hs)

theorem bottom : max N (n:ℝ) ≤ -w.1 := by
  refine h.limit (f := fun _ => max N (n:ℝ)) (g := fun w => -w.1)
    continuousAt_const (by fun_prop) ?_
  intro u L hs
  exact max_le hs.bottom (by change (n:ℝ) ≤ -u.1;linarith only [hs.range.1.2])

theorem valid (hn : 0 < N) : Loose β J (-w.1) w.2.1 := by
  have hw := hn.trans_le ((le_max_left _ _).trans h.bottom)
  have he {u L} (hs : Site W φ m B J R N L n u) :
      Trajectory.Body.Safe β J (-u.1) u.2.1 := by
    obtain ⟨_,_,hh⟩ := hs.gauge
    exact hh.valid
  have hv : ContinuousAt (fun u : Input => u.2.1.2.1*Real.sqrt (-u.1)) w := by fun_prop
  have hi : Trajectory.Body.Inside (-w.1) w.2.1 :=
    ⟨⟨h.limit (f := fun _ => Real.pi) continuousAt_const hv (fun hs => (he hs).strength.1),
       h.limit (g := fun _ => 2*Real.pi) hv continuousAt_const (fun hs => (he hs).strength.2)⟩,
      h.limit (f := fun u => |u.2.1.1|) (g := fun u => 2*Real.exp (2*(-u.1)))
        (by fun_prop) (by fun_prop) (fun hs => (he hs).mass),
      h.limit (f := fun u => ‖kinetic u.2.1‖) (g := fun _ => 1/8)
        (by fun_prop) continuousAt_const (fun hs => (he hs).matrix)⟩
  have hg : w.2.1.2.1 ≠ 0 := by
    intro hy
    have hh := hi.strength.1
    rw [hy,zero_mul] at hh
    exact (not_le.mpr Real.pi_pos) hh
  have hk : Continuous G := continuous_matrix (fun i j => continuous_G i j)
  have hc : ContinuousAt (fun u : Input => |Trajectory.Body.clock u.2.1/(-u.1)-1|) w := by
    have hd : ContinuousAt (fun u : Input => Real.sqrt (G u.2.1).det) w :=
      (hk.matrix_det.sqrt.comp (by fun_prop : Continuous (fun u : Input => u.2.1))).continuousAt
    unfold Trajectory.Body.clock
    fun_prop (disch := first | exact hw.ne' | exact pow_ne_zero 2 hg)
  refine ⟨hi,?_,h.limit (g := fun _ => 2*β/1000) hc continuousAt_const
    (fun hs => (he hs).clock),?_⟩
  · exact h.limit (f := fun u => |u.2.1.1-1|)
      (g := fun u => J*u.2.1.2.1^2/(Real.exp (-(-u.1)))^2)
      (by fun_prop) (by fun_prop (disch := positivity)) (fun hs => (he hs).bound.le)
  · exact h.limit (f := fun u => ‖kinetic u.2.1‖) (g := fun u => 1/Real.sqrt (-u.1))
      (by fun_prop) (by fun_prop (disch := positivity)) (fun hs => (he hs).small)

end NearSite
end Critical.Shield.Method.Vary
