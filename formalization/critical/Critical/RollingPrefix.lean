import Critical.RollingExtend
import Critical.ResetSchedule

/-! Continuation on the new mesh from comparisons on bounded prefixes.
The comparison is needed on the current arc only through the point
under consideration. The previous jump is charged only once. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {b : Course (Space Ω) m} {i j : ℕ} {S : ℝ}

theorem left_prefix (he : Earlier a P S j) (hc : Current a P S j t)
    (hs : 5*S ≤ 11*R/2) : Reset.PrefixCap a P j t R := by
  intro l hl x hx ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs a.i.variance_pos.le)
  rcases hl.eq_or_lt with rfl|h
  · exact hc x ⟨hx.1,ht⟩
  exact he l h x hx

theorem earlier_prefix (he : Earlier a P S (j+1)) (hs : 5*S ≤ 11*R/2) :
    Reset.PrefixCap a P j t R := by
  intro l hl x hx _
  exact (he l (Nat.lt_succ_of_le hl) x hx).trans
    (mul_le_mul_of_nonneg_right hs a.i.variance_pos.le)

structure ComparedGrid (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (y R C : ℝ) : Prop where
  cont : ∀ j ≤ a.r.k, ContinuousOn (fun t => heightAt a P j t) (a.r.arc j)
  start : a.r.logPoint 0 ≤ y →
    |heightAt a P 0 (a.r.logPoint 0)| ≤ (C+1)*a.i.variance
  jump : ∀ j < a.r.k, a.r.logPoint (j+1) ≤ y →
    Reset.PrefixCap a P j (a.r.logPoint (j+1)) R →
    |heightAt a P j (a.r.logPoint (j+1)) - heightAt a P (j+1) (a.r.logPoint (j+1))| ≤
      a.i.variance
  bound : ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, t ≤ y → Reset.PrefixCap a P j t R →
    |heightAt a P j t| ≤ (C+1)*a.i.variance

variable {C : ℝ}

theorem ComparedGrid.extend (h : ComparedGrid a P y R C)
    (hs : 5*S ≤ 11*R/2) (hc : C+1 ≤ 5*(19/20*S)) (hj' : C+2 ≤ 5*S) :
    ExtendGrid a P y S := by
  refine ⟨h.cont,?_,?_⟩
  · intro j hj hy he
    cases j with
    | zero =>
      exact (h.start hy).trans (mul_le_mul_of_nonneg_right
        (by linarith only [hj']) a.i.variance_pos.le)
    | succ j =>
      have hp := earlier_prefix (t := a.r.logPoint (j+1)) he hs
      have hh := h.jump _ hj hy hp
      have ht := h.bound _ (Nat.le_of_succ_le hj) _ (a.r.arc_right _) hy hp
      rw [abs_sub_comm] at hh
      have hz := (abs_sub_abs_le_abs_sub _ _).trans hh
      linarith only [hz,ht,mul_le_mul_of_nonneg_right hj' a.i.variance_pos.le]
  intro j hj t ht hy he hu
  exact (h.bound j hj t ht hy (left_prefix he hu hs)).trans
    (mul_le_mul_of_nonneg_right hc a.i.variance_pos.le)

end Critical.Shield.Method.Vary
