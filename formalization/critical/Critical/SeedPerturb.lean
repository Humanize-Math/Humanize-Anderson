import Critical.SeedFlow
import Critical.SeedScale

/-!
# Perturbations at intermediate Bernoulli masks

Only the earlier layers have been fully inserted. The current mask can
be arbitrary, since its contraction estimate has the same deterministic
cost as that of the complete mask.
-/
noncomputable section
namespace Critical.Modes.Run

variable {Ω : Type*} [MeasurableSpace Ω] {cells : ℕ → ℕ}
  {L : ∀ i, CutLayer Ω (cells i)} {ω : Ω} {k : ℕ} {D δ B : ℝ}

theorem partial_increment (h : Run L ω k D δ B) (j : ℕ) (hj : j < k)
    (x : Cells.Mask (cells j)) : ‖(L j).U x ω‖ ≤ 4*(L j).M/(L j).t := by
  refine (((L j).mask x ω).correction_norm (L j).M (L j).t (L j).Φ).trans ?_
  have hp := div_nonneg (L j).amplitude (L j).time.le
  rw [abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.heat_bound j hj) 2)
    hp).trans_eq (by ring)

theorem partial_potential (h : Run L ω k D δ B) (j : ℕ) (hj : j < k)
    (x : Cells.Mask (cells j)) : ‖((L j).sample x).V ω‖ ≤ B/h.τ := by
  let cost := fun i => 4*(L i).M/(L i).t
  have hv (l : ℕ) (hl : l ≤ k) :
      ‖(L l).start.V ω‖ ≤ ‖(L 0).start.V ω‖ + ∑ i ∈ Finset.range l, cost i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [h.potential_update l hl, Finset.sum_range_succ, ← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hl)) (h.increment l hl))
  have hs : (∑ i ∈ Finset.range (j+1), cost i) ≤ ∑ i ∈ Finset.range k, cost i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i _ _ =>
      div_nonneg (mul_nonneg (by norm_num) (L i).amplitude) (L i).time.le
  have hx : ‖((L j).sample x).V ω‖ ≤ ‖(L 0).start.V ω‖ + ∑ i ∈ Finset.range k, cost i := by
    refine le_trans ?_ (add_le_add le_rfl hs)
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (norm_add_le ((L j).start.V ω) ((L j).U x ω)).trans
      (add_le_add (hv j hj.le) (h.partial_increment j hj x))
  apply (le_div_iff₀ h.time).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hx h.time.le).trans ?_
  rw [mul_add]
  exact (add_le_add h.clipped le_rfl).trans h.budget

end Critical.Modes.Run

namespace Critical.Seed
open Filter

theorem micro_cost {L B C : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, i.length ≤ 2*N →
      C / micro L B i ≤ Real.exp (6*N) := by
  have hd : 0 < 8*(L+B+1) := by positivity
  filter_upwards [eventually_ge_atTop (|C| * (8*(L+B+1))+2)] with N hn
  rw [abs_of_nonneg hc] at hn
  intro i hi
  rw [div_le_iff₀ (micro_pos hl hb i), micro, ← mul_div_assoc, le_div_iff₀ hd,
    ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [hn, Nat.floor_le i.length_pos.le, hi]

end Critical.Seed
