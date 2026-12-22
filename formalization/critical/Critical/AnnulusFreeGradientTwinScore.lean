import Critical.AnnulusFreeGradientTwinDifferential
import Critical.AlarmPulseSelect

noncomputable section
namespace Critical.Shield
open Alarm Seed
open scoped ContDiff
set_option maxHeartbeats 440000

variable {β : ℝ} {q : Plan β} {m : Method q.setup}
  {K L : ℝ}

def ProbeDifferential (m : Method q.setup) (K L : ℝ) : Prop :=
  ∀ r : ℝ, PairDifferential (first m.H ∘ score (m:=(m.probes r).m)) K L

theorem Alarm.Family.probe_differential (k : Family m) (K : ℝ) :
    ∃ L, ProbeDifferential m K L := by
  letI : NeZero k.d := k.pos
  let d := Pulse.size k.d
  letI : NeZero d := ⟨(Pulse.size_pos k.d).ne'⟩
  have he (r : ℝ) : (m.probes r).m = d := by
    rcases k.probes with h|h <;> rw [h] <;> rfl
  obtain ⟨L,hL⟩ := pair_differential
    ((first_smooth m.H).comp (score_smooth (m:=d))) K
  refine ⟨L,fun r => ?_⟩
  rw [he r]
  exact hL

theorem probe_deriv {n : ℕ} [NeZero n] (H : ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (first H ∘ score) x v =
      fderiv ℝ (first H) (score x) (fderiv ℝ score x v) := by
  rw [fderiv_comp x ((first_smooth H).differentiable (by simp) _)
    (score_smooth.differentiable (by simp) x)]
  rfl

theorem ProbeDifferential.nonneg (h : ProbeDifferential m K L) : 0 ≤ L :=
  zero_le_one.trans (h 1).positive

end Critical.Shield
