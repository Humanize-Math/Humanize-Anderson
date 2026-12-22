import PaperAlignment.DetailPaths

/-! Dyadic estimates in Appendix I. The initial bound on the mass
difference is needed at one fixed lower vertex only. -/
noncomputable section
namespace Critical.Paths
open Dyadic Filter Topology

variable {η c C R : ℝ} {j k : ℕ} {V : ℕ → ℝ}

theorem shadow_sum {X : Type*} [PseudoMetricSpace X] (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ z : ℕ → X,
    (∀ i, j ≤ i → i < k → dist (z i) (z (i+1)) ≤ C * Real.exp (-c * scale i)) →
      dist (z k) (z j) ≤ C * (∑' i : ℕ, Real.exp (-c*scale (j+i))) ∧
      C * (∑' i : ℕ, Real.exp (-c*scale (j+i))) ≤ 2*C*Real.exp (-c*scale j) := by
  have hl : Tendsto (fun n => Real.exp (-c*scale n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (scale_tendsto.const_mul_atTop hc)
  filter_upwards [hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj
  intro k hjk z h
  obtain ⟨hs,he⟩ := exp_series hc j
  constructor
  · have hh : dist (z k) (z j) ≤ C * ∑ i ∈ Finset.range (k-j), Real.exp (-c*scale (j+i)) := by
      induction k, hjk using Nat.le_induction with
      | base => simp
      | succ k hjk ih =>
        rw [show k+1-j=k-j+1 by omega,Finset.sum_range_succ,Nat.add_sub_of_le hjk,mul_add]
        refine (dist_triangle _ (z k) _).trans ?_
        rw [dist_comm (z (k+1)),add_comm]
        exact add_le_add (ih (fun i hi h' => h i hi (by omega))) (h k hjk (by omega))
    exact hh.trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun i _ => (Real.exp_pos _).le)) hC.le)
  · refine (mul_le_mul_of_nonneg_left he hC.le).trans ?_
    rw [geometric,one_mul]
    have hb := div_le_div_of_nonneg_left (Real.exp_pos (-c*scale j)).le
      (by norm_num : (0:ℝ) < 1/2)
      (show 1/2 ≤ 1-Real.exp (-c*scale j) by linarith only [hj])
    exact (mul_le_mul_of_nonneg_left hb hC.le).trans_eq (by ring)

theorem MassSteps.prefix_bound (h : MassSteps C η c j k V)
    (hC : 0 < C) (hη : 0 < η) (hc : 0 < c)
    (hs : ∀ i, j ≤ i → i < k → C*scale i^(-η) ≤ 1/2)
    (hv : |V j| ≤ R) :
    ∀ l, j ≤ l → l ≤ k →
      |V l| ≤ Real.exp (2*poly C η j)*(R+2*geometric C c j) := by
  intro l hj hl
  have hh : MassSteps C η c j l V := fun i hi hi' => h i hi (hi'.trans_le hl)
  exact (hh.ascend hj hC hη hc (fun i hi hi' => hs i hi (hi'.trans_le hl))).trans
    (mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) (Real.exp_pos _).le)

theorem MassSteps.interval_error (h : MassSteps C η c j k V) (hj : j ≤ k)
    (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) (hr : 0 ≤ R)
    (hv : ∀ i, j ≤ i → i ≤ k → |V i| ≤ R) :
    |V j - V k| ≤ poly C η j * R + geometric C c j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [sub_self,abs_zero]
    have he := (exp_series hc k).2
    have hg : 0 ≤ geometric 1 c k := (tsum_nonneg fun _ => (Real.exp_pos _).le).trans he
    have hx : geometric C c k = C * geometric 1 c k := by unfold geometric; ring
    rw [hx]
    exact add_nonneg (mul_nonneg (poly_nonneg hC hη _) hr) (mul_nonneg hC.le hg)
  | of_succ j hj ih =>
    have hi := ih (fun i hi => h i (Nat.le_of_succ_le hi))
      (fun i hi => hv i (Nat.le_of_succ_le hi))
    have hu := mul_le_mul_of_nonneg_left (hv _ (Nat.le_succ j) hj)
      (mul_pos hC (Real.rpow_pos_of_pos (scale_pos j) (-η))).le
    have hw := (h j le_rfl hj).trans (add_le_add hu (geometric_step hC hc j))
    rw [← poly_diff C hη] at hw
    linarith only [abs_sub_le (V j) (V (j+1)) (V k),hw,hi]

end Critical.Paths
