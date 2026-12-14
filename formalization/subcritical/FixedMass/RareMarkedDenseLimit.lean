import FixedMass.RareRayleighScales

/-! Uniform boundedness extends the smooth-probe commutator limit to
all fixed inputs on a family of expanding Hilbert spaces. -/

open Filter Function MeasureTheory PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_rareNorm_of_dense_probes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℝ (H n)]
    (A : ∀ _ n : ℕ, E →L[ℝ] H n) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᶠ p in rareIteratedLimit, ‖A p.1 p.2‖ ≤ C)
    (P : E → Prop)
    (hApprox : ∀ (u : E) {ε : ℝ}, 0 < ε → ∃ v : E, P v ∧ ‖u-v‖ < ε)
    (hP : ∀ v, P v → Tendsto (fun p : ℕ × ℕ => ‖A p.1 p.2 v‖) rareIteratedLimit (𝓝 0))
    (u : E) : Tendsto (fun p : ℕ × ℕ => ‖A p.1 p.2 u‖) rareIteratedLimit (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let d := (ε/2)/(C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨v,hv,hdist⟩ := hApprox u hd
  have hD : C*d ≤ ε/2 := by
    dsimp only [d]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hε.le]
  filter_upwards [hBound,Metric.tendsto_nhds.1 (hP v hv) (ε/2) (half_pos hε)] with p hp hv'
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)] at hv' ⊢
  have h₁ : ‖A p.1 p.2 (u-v)‖ ≤ C*‖u-v‖ :=
    ((A p.1 p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have h₂ : ‖A p.1 p.2 u‖ ≤ ‖A p.1 p.2 (u-v)‖+‖A p.1 p.2 v‖ := by
    have h := norm_add_le (A p.1 p.2 (u-v)) (A p.1 p.2 v)
    rwa [← map_add,sub_add_cancel] at h
  have h₃ : C*‖u-v‖ ≤ ε/2 := (mul_le_mul_of_nonneg_left hdist.le hC).trans hD
  linarith only [h₁,h₂,h₃,hv']

end FixedMass
