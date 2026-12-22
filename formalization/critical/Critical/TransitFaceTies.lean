import Critical.TransitFaceStop

/-! All faces at the stopping time remain inside the comparison
window, including extra insertions at that same time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFaceTiesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
namespace MeanPath
variable {R A u y t : ℝ} {a : Course (Space Ω) m} {i j : ℕ}


namespace FaceStop
variable (h : FaceStop a P R j y i t)
include h

theorem through_of_bound (hr : Inward a P R A)
    (ht : |heightAt a P i t| ≤ (4*R+1)*a.i.variance) :
    Through a P t R := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl u hu hu'
    have h₀ : 4*R*a.i.variance ≤ 5*R*a.i.variance :=
      mul_le_mul_of_nonneg_right (by linarith only [hr.large]) a.i.variance_pos.le
    rcases lt_trichotomy l i with hlt|he|hgt
    · exact (h.past _ hlt _ hu).le.trans h₀
    · subst l
      rcases hu'.eq_or_lt with he|hu'
      · subst u
        exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hr.large]) a.i.variance_pos.le)
      exact (h.before _ hu hu').le.trans h₀
    have hu'' := h.face.inside.2.trans ((a.r.logPoint_mono hgt).trans hu.1)
    have he := le_antisymm hu' hu''
    subst u
    have hs : priorSafe a P l := by
      refine hr.reliable.2 _ hl ?_
      intro n hn x hx
      have hxt := hx.2.trans ((a.r.logPoint_mono hn).trans hu.1)
      exact (ih n hn (hn.le.trans hl) x hx hxt).trans_lt
        (mul_lt_mul_of_pos_right (by linarith only [hr.large,hr.gap]) a.i.variance_pos)
    have hd := hr.reliable.1 _ hl hs i hgt.le _ h.face.inside hu
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hd
    linarith only [hh,ht,a.i.variance_pos,mul_le_mul_of_nonneg_right hr.large a.i.variance_pos.le]

theorem through (hr : Inward a P R A)
    (hc : ∀ l ≤ a.r.k, ContinuousOn (heightAt a P l) (a.r.arc l))
    (h₀ : |heightAt a P 0 (a.r.logPoint 0)| < 4*R*a.i.variance) :
    Through a P t R :=
  h.through_of_bound hr (h.overshoot hr hc h₀)

omit h in
private theorem initial_radial {w b : ℝ} (hw : 0 < w) (hR : 100 < R) :
    Nonempty (Cap.Radial R w b b (Real.exp (2*(t-t)))) := by
  refine ⟨⟨0,fun _ => 0,fun _ => b,fun _ _ => b,fun _ _ => 0,fun _ => 0,0,
    hw,le_rfl,by simpa using hR,by simp,monotone_const,by simp,by simp,by simp,
    ?_,?_,?_,?_,?_⟩⟩ <;> intro i hi <;> omega

theorem radial (hr : Inward a P R A) (hR : 100 < R)
    (hc : ∀ l ≤ a.r.k, ContinuousOn (heightAt a P l) (a.r.arc l))
    (l : ℕ) (hl : l ≤ i) (u : ℝ) (hu : u ∈ a.r.arc l) (hut : u ≤ t) :
    Nonempty (Cap.Radial R a.i.variance (heightAt a P l u) (heightAt a P i t)
      (Real.exp (2*(t-u)))) := by
  by_cases h₀ : |heightAt a P 0 (a.r.logPoint 0)| < 4*R*a.i.variance
  · exact hr.radial t (h.through hr hc h₀) i h.face l hl u hu hut
  have he : i = 0 := by
    by_contra hn
    exact h₀ (h.past 0 (Nat.pos_of_ne_zero hn) _ (a.r.arc_left 0))
  subst i
  have ht : t = a.r.logPoint 0 := by
    refine le_antisymm (not_lt.mp ?_) h.face.inside.1
    exact fun h' => h₀ (h.before _ (a.r.arc_left 0) h')
  have he := Nat.eq_zero_of_le_zero hl
  subst l
  have he := le_antisymm hut (ht.le.trans hu.1)
  subst u
  exact initial_radial a.i.variance_pos hR

end FaceStop
end MeanPath
end Critical.Shield.Method
