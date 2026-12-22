import PaperAlignment.EarlierSplitCost

/-! Pointwise maximum of finitely many error seminorms, without a cardinality factor. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


theorem Cost.right {p : E → ℝ} (h : Cost p) {c : ℝ} (hc : 0 ≤ c) :
    Cost (fun x => p x*c) := by
  simpa only [mul_comm c] using h.factor hc

theorem Cost.divide {p : E → ℝ} (h : Cost p) {c : ℝ} (hc : 0 ≤ c) :
    Cost (fun x => p x/c) := by
  simp only [div_eq_mul_inv]
  exact h.right (inv_nonneg.mpr hc)

theorem Cost.join {p q : E → ℝ} (hp : Cost p) (hq : Cost q) :
    Cost (fun x => max (p x) (q x)) where
  scale := by intro c x;rw [hp.scale,hq.scale,mul_max_of_nonneg _ _ (abs_nonneg c)]
  add := by
    intro x y
    refine max_le ((hp.add _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
    exact (hq.add _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem Cost.finance {p : E → ℝ} (hp : Cost p) {q : ℕ → E → ℝ} {I : Finset ℕ}
    (hq : ∀ i ∈ I, Cost (q i)) :
    ∃ r : E → ℝ, Cost r ∧ ∀ x t, r x ≤ t ↔ p x ≤ t ∧ ∀ i ∈ I, q i x ≤ t := by
  induction I using Finset.induction_on with
  | empty => exact ⟨p,hp,fun x t => by simp⟩
  | @insert i I hi ih =>
    obtain ⟨r,hr,h⟩ := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
    refine ⟨_,(hq i (Finset.mem_insert_self _ _)).join hr,fun x t => ?_⟩
    simp only [max_le_iff,h,Finset.forall_mem_insert]
    exact and_left_comm

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
