import Critical.FixedTrackJoint
import Critical.FixedTrackUniform

/-! Scale-varying tests have a common first-order approximation.
The principal symbol and the potential vary, while the reference
operators agree at the two ends of each secant. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal Topology InnerProductSpace
local instance fixedTrackChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 175000



namespace FixedTrack
open Screen
open Alarm.Mass
open RealAxis (Controlled)


def settings (Z : ℝ) := extras (-(-Critical.Budget.a*Z)) (dampRate Z)

def predicted (Z : ℝ) (p v : Triple) (f : Fourier → ℝ) :=
  let q := (p, settings Z)
  fderiv ℝ f (read q) (fderiv ℝ read q (v,0))

theorem settings_cont {t : ℕ → ℝ} {Z : ℝ} (ht : Tendsto t atTop (𝓝 Z)) :
    Tendsto (fun n => settings (t n)) atTop (𝓝 (settings Z)) := by
  have hc : Continuous dampRate := by unfold dampRate;fun_prop
  exact extras_cont (ht.const_mul (-Critical.Budget.a)).neg ((hc.tendsto _).comp ht)

theorem moving_test {θ t : ℕ → ℝ} {x y : ℕ → Triple} {p v : Triple} {Z : ℝ}
    {f : ℕ → Fourier → ℝ}
    (h : Chord θ x y p v) (ht : Tendsto t atTop (𝓝 Z)) (hf : ∀ n, Controlled (t n) (f n))
    (hs : ContDiffAt ℝ 1 read (p,settings Z)) :
    Tendsto (fun n =>
      (f n (read (x n,settings (t n))) - f n (read (y n,settings (t n)))) / θ n -
        predicted Z p v (f n)) atTop (𝓝 0) := by
  have he := h.pair (frozen h.ne (settings_cont ht))
  have hr := he.map (hs.hasStrictFDerivAt le_rfl)
  exact chord_test hr ht hf

end FixedTrack
end Critical.Shield.Method.Vary.Lens
