import PaperAlignment.AmplitudeNoise
import Critical.AlarmPulseSelect

/-! The action on a finite detecting family must be a permutation,
including multiplicities, since the decision uses a smooth maximum. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
open Shield Shield.Alarm Seed
variable {β : ℝ} {s : Setup β} {m : Method s} (r : Axes)

theorem cancel_axes (u : Axes) : (u.compose r).compose r.back = u := by
  refine Prod.ext (Equiv.ext fun i => ?_) (funext fun i => ?_)
  · simp [Axes.compose,Axes.back]
  · simp only [Axes.compose,Axes.back,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases u.2 i <;> cases r.2 (u.1 i) <;> rfl

def rearrange : Equiv.Perm Axes where
  toFun u := u.compose r
  invFun u := u.compose r.back
  left_inv := cancel_axes r
  right_inv u := by
    have hh : r.back.back = r := by
      exact Prod.ext rfl (funext fun i => by simp [Axes.back])
    simpa only [hh] using cancel_axes r.back u

def positions (n : ℕ) : Equiv.Perm (Fin (Pulse.size n)) :=
  let e := Fintype.equivFin (Fin n × Axes)
  e.symm.trans (((Equiv.refl (Fin n)).prodCongr (rearrange r)).trans e)

theorem orbit_position {n : ℕ} (u : Fin n → Pulse) (j : Fin (Pulse.size n)) :
    Pulse.orbit u (positions r n j) = (Pulse.orbit u j).permute r := by
  simp only [positions,Equiv.trans_apply,Equiv.symm_apply_apply,Pulse.orbit,
    Equiv.prodCongr_apply,Equiv.refl_apply,Pulse.permute_twice]
  rfl

def SymmetricProbes (m : Method s) : Prop :=
  ∀ (w : ℝ), 0 < w → ∀ r : Axes, ∃ e : Equiv.Perm (Fin (m.probes w).m),
    ∀ i y, (m.probes w).p (e i) (r.back.act y) = r.pull ((m.probes w).p i y)

theorem permute_tests {n : ℕ} [NeZero n] (u : Fin n → Pulse) (w : ℝ) (i y) :
    ((orbitBank u).tests w).p (positions r n i) (r.back.act y) =
      r.pull (((orbitBank u).tests w).p i y) := by
  change (Pulse.orbit u (positions r n i)).probe w (r.back.act y) =
    r.pull ((Pulse.orbit u i).probe w y)
  rw [orbit_position,Pulse.permute_probe,r.act_back]

theorem score_reindex {n : ℕ} [NeZero n] {x y : Fin n → ℝ} (e : Equiv.Perm (Fin n))
    (h : ∀ i, y (e i) = x i) : Shield.score y = Shield.score x := by
  have hh : total y = total x := by
    unfold total
    rw [← Equiv.sum_comp e (fun j => Real.exp (sharp n * y j))]
    simp only [h]
  rw [Shield.score,Shield.score,hh]

theorem normalize_symmetric {φ : UnitTorusMollifier} (h : SymmetricKernel φ) :
    SymmetricKernel (Density.normalize φ).φ := by
  intro u x
  simp only [Density.normalize,realMollifierDilation4,← u.act_smul,h u]

end Critical.Amplitude
