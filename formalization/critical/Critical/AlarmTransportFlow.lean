import Critical.AlarmTransportKernel

/-! Initial-layer errors and transported source bounds for the second
and third projected moments, in physical time. The estimates permit
any number of jumps with a bounded total cost. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

abbrev ProjectionFamily := ℝ → ℕ → ℝ → UnitTorusL2

structure FlowCost (k : ℕ) (t : ℕ → ℝ) (U V : ProjectionFamily) (H N : ℝ) : Prop where
  seed₂ : ∀ y, t 0 ≤ y → y ≤ t (k+1) →
    volumeCost (U y 0 (t 0)) ≤ H/Real.sqrt N * Real.exp (-(y-t 0))
  seed₃ : ∀ y, t 0 ≤ y → y ≤ t (k+1) →
    volumeCost (V y 0 (t 0)) ≤ radiusTime (t 0) * (H/N)
  changes₂ : ∀ j ≤ k, ∀ y ∈ Icc (t j) (t (j+1)),
    (∑ l ∈ Finset.range j, jumpCost t (U y) l) ≤ H/N
  changes₃ : ∀ j ≤ k, ∀ y ∈ Icc (t j) (t (j+1)),
    (∑ l ∈ Finset.range j, jumpCost t (V y) l) ≤ radiusTime y * (H/N/N)
  cont₂ : ∀ y, ∀ j ≤ k, ContinuousOn (U y j) (Icc (t j) (t (j+1)))
  cont₃ : ∀ y, ∀ j ≤ k, ContinuousOn (V y j) (Icc (t j) (t (j+1)))
  smooth₂ : ∀ y ≤ t (k+1), ∀ j ≤ k, ∀ x ∈ Ioo (t j) (t (j+1)), x ≤ y →
    ∃ d, HasDerivAt (U y j) d x ∧ volumeCost d ≤ H/N * Real.exp (x-y)
  smooth₃ : ∀ y ≤ t (k+1), ∀ j ≤ k, ∀ x ∈ Ioo (t j) (t (j+1)), x ≤ y →
    ∃ d, HasDerivAt (V y j) d x ∧
      volumeCost d ≤ radiusTime x * (H/N/N + H/N * Real.exp (-(x-t 0)))

namespace FlowCost
variable {k : ℕ} {t : ℕ → ℝ} {U V : ProjectionFamily} {H N : ℝ}
    (d : FlowCost k t U V H N) (ho : ∀ l ≤ k, t l ≤ t (l+1))
    (hH : 0 ≤ H) (hN : 0 < N)
    {j : ℕ} (hj : j ≤ k) {y : ℝ} (hy : y ∈ Icc (t j) (t (j+1)))

include ho hj hy in
theorem window : y ∈ Icc (t 0) (t (k+1)) := by
  have hh (i l : ℕ) (h : i ≤ l) (hl : l ≤ k+1) : t i ≤ t l := by
    induction h with
    | refl => exact le_rfl
    | @step l _ ih =>
      exact (ih (Nat.le_of_succ_le hl)).trans (ho l (Nat.le_of_succ_le_succ hl))
  exact ⟨(hh 0 j (Nat.zero_le _) (Nat.le_succ_of_le hj)).trans hy.1,
    hy.2.trans (hh (j+1) (k+1) (Nat.succ_le_succ hj) le_rfl)⟩

include d ho hH hN hj hy

theorem two :
    volumeCost (U y j y) ≤ H/Real.sqrt N * Real.exp (-(y-t 0)) + 2*(H/N) := by
  obtain ⟨hm,hx⟩ := window ho hj hy
  refine (transport_pieces (div_nonneg hH hN.le) hy (fun i hi => ho i (hi.trans hj))
    (fun i hi => d.cont₂ y i (hi.trans hj)) (fun i hi => d.smooth₂ y hx i (hi.trans hj))).trans ?_
  linarith only [d.seed₂ y hm hx,d.changes₂ j hj y hy]

theorem three :
    volumeCost (V y j y) ≤ radiusTime y * (2*(H/N/N) + 2*(H/N) * Real.exp (-(y-t 0))) := by
  obtain ⟨hm,hx⟩ := window ho hj hy
  let A := radiusTime y * (H/N/N + H/N * Real.exp (-(y-t 0)))
  have ht := pos y
  have hp : 0 ≤ A := by unfold A; positivity
  refine (transport_pieces hp hy (fun i hi => ho i (hi.trans hj))
    (fun i hi => d.cont₃ y i (hi.trans hj)) ?_).trans ?_
  · intro l hl z hz hzy
    obtain ⟨u,hu,hu'⟩ := d.smooth₃ y hx l (hl.trans hj) z hz hzy
    exact ⟨u,hu,hu'.trans (cubic_weight hzy (t 0) (by positivity) _)⟩
  have he := cubic_weight hm (t 0) (le_refl (0:ℝ)) (H/N)
  simp only [sub_self, neg_zero, Real.exp_zero,mul_one,zero_add] at he
  have hf := he.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hm)))
  unfold A
  linarith only [hf,d.seed₃ y hm hx,d.changes₃ j hj y hy]

end FlowCost
end Critical.Shield.Alarm.Mass
