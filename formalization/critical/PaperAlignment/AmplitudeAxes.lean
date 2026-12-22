import PaperAlignment.AmplitudeColumns
import Critical.MaskProbeAxes

/-! Signed permutations act simultaneously on the test and the
physical torus. This uses actual L² classes of the four-dimensional
characters, not a free symbolic reindexing. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
variable {f : Grid 4 → ℝ} (r : Axes) (k : Grid 4)
theorem frequency_action : periodicFrequency 1 (r.act k) = r.act (periodicFrequency 1 k) := by
  ext i
  simp only [periodicFrequency,gridPoint,Axes.act]
  cases r.2 i <;> simp

theorem mode_joint (x : UnitTorus) :
    torusOperatorModeFn 1 (r.act k) (r.act x) = torusOperatorModeFn 1 k x := by
  unfold torusOperatorModeFn
  congr 1
  rw [← Equiv.prod_comp r.1 (fun j => fourier (k j) (x j))]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Axes.act,fourier_apply]
  cases r.2 i <;> simp

theorem mode_pull :
    r.pull (torusOperatorMode 1 (r.act k)) = torusOperatorMode 1 k := by
  apply Lp.ext
  have he := (r.act_preserving (A := AddCircle (1:ℝ))).quasiMeasurePreserving.ae_eq_comp
    (torusOperatorMode_coe (L:=1) (r.act k))
  filter_upwards [r.pull_coe (torusOperatorMode 1 (r.act k)),he,
    torusOperatorMode_coe (L:=1) k] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((mode_joint r k x).trans h₃.symm))

theorem obs_pull {S T : UnitTorusOperator}
    (h : ∀ z, r.pull (S z) = T (r.pull z)) :
    obs (r.act k) S = obs k T := by
  let e := torusOperatorMode 1 (r.act k)
  change (⟪e,S e⟫_ℂ).re = (⟪torusOperatorMode 1 k,T (torusOperatorMode 1 k)⟫_ℂ).re
  rw [← r.pull.inner_map_map e (S e),h,show r.pull e = _ from mode_pull r k]

theorem signed_axes (h : ∀ r : Axes, ∀ k, f (r.act k) = f k) : AxisSymmetry f := by
  constructor
  · intro i
    let r : Axes := (Equiv.swap i 0,fun _ => false)
    have he : r.act (axis 0) = axis i := by
      funext a
      simp only [r,Axes.act,axis,Pi.single_apply,Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [← he,h]
  · intro i j hij
    let r : Axes := (Equiv.refl _,fun l => decide (l=j))
    have he : r.act (axis i + axis j) = axis i-axis j := by
      funext a
      by_cases ha : a = j
      · subst a
        simp [r,Axes.act,axis,Pi.single_apply,hij.symm]
      simp [r,Axes.act,axis,Pi.single_apply,ha]
    rw [← he,h]

#print axioms obs_pull
end Critical.Amplitude
