import Critical.SeedPaint
import Critical.MaskHeatMoment

/-! Second moments of the complete mask at each insertion, and of
all earlier insertions viewed as a single perturbation. -/
noncomputable section
namespace Critical.Seed.Paint
open Modes Shield
set_option maxHeartbeats 480000

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) {n : ℝ} (hn : 0 < n) (d : Sample Z)

theorem full_moment (j : ℕ) (ω : Z) :
    HasMoment (((p.flow r hn).layer d j).full ω).U (64*s.M/n^2) := by
  have he : (((p.flow r hn).layer d j).full ω).M = s.M := max_eq_right s.amp
  rw [Screen.Change.U,he,p.full r hn d j ω]
  exact correction_moment s.nonneg (r.pos (j+1))
    (div_pos (r.pos (j+1)) (sq_pos_of_pos hn)) rfl (χ_measurable _) (χ_range _)
    (p.m j ω) (p.range j ω)

theorem accumulated (j : ℕ) (ω : Z) :
    HasMoment (((p.flow r hn).before d j).V ω - d.V ω) ((j:ℝ)*(64*s.M/n^2)) := by
  induction j with
  | zero =>
    rw [Flow.before, sub_self, Nat.cast_zero, zero_mul]
    exact HasMoment.zero
  | succ j ih =>
    have h := ih.add (p.full_moment r hn d j ω)
    rw [((p.flow r hn).layer d j).full_U ω s.amp] at h
    rw [Flow.before,Nat.cast_succ,add_mul,one_mul]
    change HasMoment (((p.flow r hn).before d j).V ω +
      ((p.flow r hn).layer d j).U (fun _ => true) ω - d.V ω) _
    rw [add_sub_right_comm]
    exact h

end Critical.Seed.Paint

