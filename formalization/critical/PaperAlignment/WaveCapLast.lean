import Critical.AlarmTiltRecover
import Critical.StripThrough

/-! The survey bounds the pre-insertion arcs. The final arc is a singleton,
and its jump is small compared to the variance of the original cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L R A H : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath
variable {rates : Contact.Rates} {tail : TailRange}


theorem survey_through [StandardBorelSpace Ω] [Nonempty Ω]
    (hd : Tilt.Data W φ m L B J A rates tail H) (hr : A < 5*R) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      Record.Corridor N a.i → 0 < a.r.k → Half.Domain W φ m L B J A a →
        Through a P (-β*N) R := by
  filter_upwards [hd.last,Tilt.tiny q.beta hr] with N hn he
  intro a ha hc hk hu
  obtain ⟨hp,hjump⟩ := hn ha hu
  have hh (i : ℕ) (hi : i < a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) :
      |heightAt a P i t| ≤ A*a.i.variance :=
    (hu.1 i hi (fun l hl => hp l (hl.trans hi)) t ht).le
  intro i hi y hy _
  rcases hi.eq_or_lt with heq|hl
  · subst i
    rw [a.r.last_arc,mem_singleton_iff] at hy
    subst y
    let j := a.r.k-1
    have hj : j < a.r.k := Nat.sub_lt hk Nat.one_pos
    have ht := a.r.arc_right j
    have hd' := hjump j hj
    dsimp only at hd'
    rw [show j+1 = a.r.k from Nat.sub_add_cancel hk] at ht hd'
    have h₀ : (N⁻¹)^3 ≤ (N⁻¹)^2*a.i.variance := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (inv_le_pair hc) (sq_nonneg _)
    have h₁ := (abs_sub_abs_le_abs_sub _ _).trans (hd'.trans h₀)
    linarith only [h₁,hh j hj _ ht,mul_le_mul_of_nonneg_right he.2
      a.i.variance_pos.le,mul_nonneg (sq_nonneg N⁻¹) a.i.variance_pos.le]
  exact (hh i hl y hy).trans (mul_le_mul_of_nonneg_right hr.le a.i.variance_pos.le)

end Critical.Shield.Method.Vary
