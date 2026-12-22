import Critical.TransitArcPinVariances
import Critical.AlarmMassPacking

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 210000

open Shield.Alarm.Mass ProbabilityTheory Seed

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B C D E w κ ρ : ℝ} {F G X Y : Ω → ℝ} {b : Seed.Cover w}

theorem SpreadAt.of_square (hf : MemLp F 2 μ) (ha : 0 ≤ A)
    (h : (∫ z, (F z)^2 ∂μ) ≤ A^2) : SpreadAt μ F A := by
  refine ⟨hf,ha,?_⟩
  rw [variance_def' hf]
  exact (sub_le_self _ (sq_nonneg _)).trans h

theorem SpreadAt.far (hx : SpreadAt μ X A) (hy : SpreadAt μ Y A)
    (hf : SpreadAt μ F A) (hg : MemLp G 2 μ) (hi : IndepFun F G μ)
    (he : SpreadAt μ (X-F) E) (hd : SpreadAt μ (Y-G) E) :
    cov μ X Y ≤ 2*A*E := by
  have hc : cov μ F G = 0 :=
    sub_eq_zero.mpr (hi.integral_mul_of_integrable (hf.mem.integrable one_le_two)
      (hg.integrable one_le_two))
  have h₁ := (le_abs_self _).trans (he.covariance hy)
  have h₂ := (le_abs_self _).trans (hd.covariance hf)
  rw [cov_diff hx.mem hf.mem hy.mem] at h₁
  rw [cov_diff hy.mem hg hf.mem,cov_swap μ Y,cov_swap μ G,hc] at h₂
  linarith only [h₁,h₂]

theorem cov_finite {ι : Type} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hy : MemLp Y 2 μ) :
    cov μ (fun z => ∑ i, f i z) Y = ∑ i, cov μ (f i) Y := by
  have hh (i : ι) : Integrable (fun z => f i z*Y z) μ := (hf i).integrable_mul hy
  simp only [cov,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hh i),
    integral_finset_sum _ (fun i _ => (hf i).integrable one_le_two),Finset.sum_mul,
    Finset.sum_sub_distrib]

end Critical.LinearFlow.Meter
