import Critical.RadialTransfer
import Critical.RadialBudget

/-! A zero-length radial interval costs at most one variance, even
with multiple endpoint insertions. The same bound on a prospective
new course follows from the actual one-step estimates. -/
noncomputable section

namespace Critical.Cap.Radial

theorem at_one {R q x y : ℝ} (h : Radial R q x y 1) : |x - y| ≤ q := by
  have he : h.t h.k = h.t 0 :=
    sub_eq_zero.mp (by simpa only [Real.exp_eq_one_iff,mul_eq_zero,
      (by norm_num : (2:ℝ) ≠ 0),false_or] using h.ratio.symm)
  have ht (i : ℕ) (hi : i ≤ h.k) : h.t i = h.t 0 :=
    le_antisymm ((h.ordered hi).trans_eq he) (h.ordered (Nat.zero_le _))
  have hi (j : ℕ) (hj : j < h.k) :
      Real.exp (2*h.t 0)*|h.m (j+1) - h.m j| ≤ h.e j*q := by
    have hu := h.jump j hj
    rw [ht _ hj,← ht j hj.le,h.start j hj,ht j hj.le] at hu
    exact hu
  refine le_trans (le_of_eq (congrArg₂ (fun a b => |a-b|) h.first h.last)) ?_
  dsimp only
  rw [he,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hs := dist_le_range_sum_dist h.m h.k
  simp only [Real.dist_eq] at hs
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ ((Finset.sum_mul _ h.e q).symm.le.trans
    (mul_le_of_le_one_left h.qpos.le h.small))
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_sub_comm]
  exact hi j (Finset.mem_range.mp hj)

end Critical.Cap.Radial

namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B L J τ : ℝ} {q : Plan β} {m : Method q.setup}
  {a b : Course (Space Ω) m} {i j : ℕ} {u x y R A : ℝ}


def Tie (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) : Prop :=
  ∀ j ≤ a.r.k, priorSafe a P j → ∀ i ≤ j, ∀ t ∈ a.r.arc i, t ∈ a.r.arc j →
    |heightAt a P j t - heightAt a P i t| ≤ a.i.variance

theorem tie_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ a : Course (Space Ω) m, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → Tie a P := by
  filter_upwards [post_scalar W φ m (L+1) B hm,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (q.setup.loss.K+1)] with n hp hn hk
  intro a ha hr j hj hs i hi t ht ht'
  subst n
  obtain ⟨hl,hu⟩ := jump_budget hr hn hk
  have hb : (j:ℝ)*(a.i.length⁻¹)^3 ≤ a.i.variance := by
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left a.i.variance_pos.le
        ((mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
          (sq_nonneg _)).trans hl))
  refine le_trans ?_ hb
  clear hb
  have hpos := a.i.length_pos
  induction j,hi using Nat.le_induction with
  | base => rw [sub_self,abs_zero]; positivity
  | succ j hij ih =>
    have hp' : priorSafe a P j := fun l hl => hs _ (hl.trans (Nat.lt_succ_self _))
    have h₀ : t = a.r.logPoint (j+1) :=
      le_antisymm (ht.2.trans (a.r.logPoint_mono (Nat.succ_le_succ hij))) ht'.1
    have hx : t ∈ a.r.arc j := h₀.symm ▸ a.r.arc_right j
    have hv := hp a rfl hr.origin j hj hs
    dsimp only at hv
    have hv' : |heightAt a P (j+1) t - heightAt a P j t| ≤ (a.i.length⁻¹)^3 := by
      rwa [h₀]
    refine (abs_sub_le _ (heightAt a P j t) _).trans ((add_le_add hv'
      (ih (Nat.le_of_succ_le hj) hp' hx)).trans_eq ?_)
    push_cast
    ring


end Critical.Shield.Method.MeanPath
