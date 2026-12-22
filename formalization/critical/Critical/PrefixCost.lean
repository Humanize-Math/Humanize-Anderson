import Critical.NuclearPath
import Critical.MaskedNuclear

/-! Nuclear distances from the initial resolvent along a finite prefix.
No integrability or nuclearity is required of individual resolvents. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem compose_cost {A B C : Ω → UnitTorusOperator}
    (ha : Measurable A) (hc : Measurable C)
    (hab : (∀ ω, Nuclear (A ω - B ω)) ∧ Integrable (fun ω => nuc (A ω - B ω)) μ)
    (hbc : (∀ ω, Nuclear (B ω - C ω)) ∧ Integrable (fun ω => nuc (B ω - C ω)) μ) :
    (∀ ω, Nuclear (A ω - C ω)) ∧ Integrable (fun ω => nuc (A ω - C ω)) μ := by
  have hn (ω) : Nuclear (A ω - C ω) := by
    simpa only [sub_add_sub_cancel] using (hab.1 ω).add (hbc.1 ω)
  have hm : Measurable (fun ω => nuc (A ω - C ω)) := by
    letI := separableSpace_unitTorusL2
    exact measurable_nuc_of_apply (T := fun ω => A ω - C ω) (fun u =>
      (ha.apply_continuousLinearMap u).sub (hc.apply_continuousLinearMap u))
  refine ⟨hn,(hab.2.add hbc.2).mono' hm.aestronglyMeasurable ?_⟩
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hn ω).nonneg]
    exact nuc_triangle (hab.1 ω) (hbc.1 ω)

/-- A full mask at the preceding layer is the empty mask at the next
one. The triangle inequality then adds a single integrable cost. -/
theorem prefix_cost {cells : ℕ → ℕ}
    (R : ∀ i, Cells.Mask (cells i) → Ω → UnitTorusOperator) (m : ℕ)
    (join : ∀ i < m, R i (fun _ => true) = R (i+1) (fun _ => false))
    (meas : ∀ i ≤ m, ∀ x, Measurable (R i x))
    (h : ∀ i ≤ m, ∀ x y, (∀ ω, Nuclear (R i x ω - R i y ω)) ∧
      Integrable (fun ω => nuc (R i x ω - R i y ω)) μ)
    (i : ℕ) (hi : i ≤ m) (x : Cells.Mask (cells i)) :
    (∀ ω, Nuclear (R 0 (fun _ => false) ω - R i x ω)) ∧
      Integrable (fun ω => nuc (R 0 (fun _ => false) ω - R i x ω)) μ := by
  induction i with
  | zero => exact h 0 hi _ x
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi) (fun _ => true)
    rw [join i hi] at prev
    exact compose_cost (meas 0 (Nat.zero_le m) _) (meas _ hi x) prev
      (h _ hi (fun _ => false) x)

end Critical.Modes
