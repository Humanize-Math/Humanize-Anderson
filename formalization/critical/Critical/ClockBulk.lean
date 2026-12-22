import Critical.ClockDecay

/-!
§9. The two boundary errors use the distances from the observation
interval to the ends of the capped interval. The rates need not depend
on the number of smooth pieces. A change at one radius can itself
consist of several insertions.
-/
noncomputable section
namespace Critical.TwoLoop.Run
open Set
set_option maxHeartbeats 480000

structure Observations (r : Run) (K N δ : ℝ) where
  ω : ℝ
  initial : ℝ
  final : ℝ
  positive : 0 < ω
  before : δ * Real.log N ≤ ω * (r.time 0 - initial)
  after : δ * Real.log N ≤ ω * (final - r.time r.n)
  lower : ∀ j, Insertions (r.value j) (r.p j).lo
  upper : ∀ j, Insertions (r.p j).hi (r.value (j+1))
  jumps : (∑ j ∈ Finset.range r.n, ((lower j).cost + (upper j).cost)) ≤ K*N^(-δ)
  size : ∀ j < r.n, (r.p j).C ≤ K
  variance : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d, (r.p j).B t ≤ K/N
  varError : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d,
    |(r.p j).E t| ≤ 4*(r.p j).i *
      (K*((r.p j).B t)^(5/4:ℝ) + K*ω*Real.exp (-ω*(t-initial)) +
        K*ω*Real.exp (-ω*(final-t)))
  kinError : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d,
    |(r.p j).F t| ≤ 2*(r.p j).i *
      (K*((r.p j).B t)^(5/4:ℝ) + K*ω*Real.exp (-ω*(t-initial)) +
        K*ω*Real.exp (-ω*(final-t)))

namespace Observations
variable {r : Run} {K N δ : ℝ}

private theorem side {ω d : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hp : 0 < ω)
    (hd : δ * Real.log N ≤ ω*d) :
    K*ω*Real.exp (-ω*d)/ω ≤ K*N^(-δ) := by
  rw [mul_right_comm, mul_div_cancel_right₀ _ hp.ne',Real.rpow_def_of_pos hN]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hd])) hK

/-- Only the length, two numerical powers, and the raw observations
enter the total error. In particular no per-arc duration bound is used. -/
theorem estimate (h : r.Observations K N δ) (hK : 1 ≤ K) (hN : 0 < N)
    (hl : r.time r.n-r.time 0 ≤ 4*N)
    (hq : 3*(K*(K/N))^2 ≤ K*N^(-δ)/N/2)
    (hu : K*(K/N)^(5/4:ℝ) ≤ K*N^(-δ)/N/2) : r.total ≤ 7*K*N^(-δ) := by
  have hk := zero_lt_one.trans_le hK
  have hp := h.positive
  let L := K*h.ω*Real.exp (-h.ω*(r.time 0-h.initial))
  let R := K*h.ω*Real.exp (-h.ω*(h.final-r.time r.n))
  have he (t b : ℝ) : r.profile K L R h.ω b t =
      K*b^(5/4:ℝ) + K*h.ω*Real.exp (-h.ω*(t-h.initial)) +
      K*h.ω*Real.exp (-h.ω*(h.final-t)) := by
    unfold profile L R
    rw [mul_assoc (K*h.ω),mul_assoc (K*h.ω),← Real.exp_add,← Real.exp_add]
    ring_nf
  suffices Nonempty (r.Envelope K N (N^(-δ))) by
    obtain ⟨env⟩ := this
    exact env.estimate hK hN (Real.rpow_pos_of_pos hN _)
  refine ⟨h.ω,L,R,K*N^(-δ),K,K,hp,by unfold L; positivity,by unfold R; positivity,
    hk.le,hl,side hN hk.le hp h.before,side hN hk.le hp h.after,le_rfl,
    r.jumps_of_insertions h.lower h.upper h.jumps,h.variance,?_,hu,?_,?_⟩
  · intro j hj
    have hc : 0 ≤ (r.p j).C :=
      (mul_nonneg (by norm_num) (r.p j).positive.le).trans (r.p j).bound
    refine le_trans ?_ hq
    gcongr
    exact h.size j hj
  · intro j hj t ht
    rw [he]
    exact h.varError j hj t ht
  · intro j hj t ht
    rw [he]
    exact h.kinError j hj t ht

end Observations
end Critical.TwoLoop.Run
