import Critical.AnnulusFreeMotionRows
import Critical.AnnulusEvenSums
import Critical.AnnulusFreeBill

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Even
open scoped ENNReal
set_option maxHeartbeats 480000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {d₀ Y₀ Z₀ P₀ : ℝ}
    (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E)

omit [IsProbabilityMeasure μ] in
theorem Bill.vanish {V : Ω → ℝ} (hv : Bill μ V 0) : V =ᵐ[μ] 0 := by
  refine (eLpNorm_eq_zero_iff hv.meas.aestronglyMeasurable (by norm_num : (128:ℝ≥0∞) ≠ 0)).mp ?_
  exact le_antisymm (hv.bound.trans_eq ENNReal.ofReal_zero) bot_le

omit [NeZero n] in
theorem whirl_large (hl : 0 < L)
    (ht : ∀ i, ‖h i‖ ≤ 1) (hY : 0 ≤ Y₀) (hP : 0 ≤ P₀)
    (hy : ∀ i, Measurable (Y i)) (hp : ∀ i, AEStronglyMeasurable (P i) μ)
    (he : ∀ i, ∀ᵐ z ∂μ, |Y i z| ≤ Y₀ ∧ ‖P i z‖ ≤ P₀)
    (hz : ∀ i, Bound μ 256 (Z i) Z₀) :
    Bound μ 256 (whirl hm Y Z h P d₀)
      (|d₀⁻¹| *((Fintype.card (Cell n):ℝ)*(P₀*Z₀+Y₀))) := by
  have ha (i j : Cell n) :
      Bound μ 256 (fun z => Z j z • P i z - Y i z • h j) (P₀*Z₀+Y₀) := by
    refine Bound.sub ((hz j).weighted hP ((hz j).measured.smul (hp i)) ?_)
      ((Bound.constant (μ:=μ) (p:=256) (x:=Y₀) (Real.norm_of_nonneg hY).le).major
        ((hy i).aestronglyMeasurable.smul aestronglyMeasurable_const) ?_) (by decide)
    · filter_upwards [he i] with z h₁
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right h₁.2 (norm_nonneg _)
    filter_upwards [he i] with z h₁
    rw [norm_smul,Real.norm_eq_abs, Real.norm_of_nonneg hY]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht j)).trans h₁.1
  have hb (i : Cell n) : Bound μ 256
      (fun z => ∑ j, p hm i j • (Z j z • P i z - Y i z • h j)) (P₀*Z₀+Y₀) := by
    have hc (j) (_ : j ∈ (Finset.univ : Finset (Cell n))) := (ha i j).scale (p hm i j)
    have h₁ := Bound.sum (by decide) Finset.univ hc
    simp only [Real.norm_of_nonneg (p_nonneg hm i _),←Finset.sum_mul,p_row hm hl,one_mul] at h₁
    exact h₁
  have h₂ := (Bound.uniform_sum (by decide) Finset.univ (fun i _ => hb i)).scale (d₀⁻¹)
  rw [Real.norm_eq_abs,Finset.card_univ] at h₂
  exact h₂

end Critical.Tangent.FreeSum
