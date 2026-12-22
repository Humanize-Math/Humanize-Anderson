import Critical.AnnulusFreeVarianceSum
import Critical.AnnulusFreePalette

/-! Weighted sums, with the two coefficient norms kept separate. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 420000
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ} {M T B D E : ℝ} {F : ι → Ω → ℝ}

variable [IsProbabilityMeasure μ] {s : Finset ι}

theorem variance_linear (s : Finset ι) (a : ι → ℝ)
    (hi : iIndepFun F μ) (hf : Centered μ F B)
    (hB : 0 ≤ B) (ht : 0 ≤ T) (h₂ : ∀ i, eLpNorm (F i) 2 μ ≤ ENNReal.ofReal T)
    (hd : 0 ≤ D) (he : 0 ≤ E)
    (ha : (∑ i ∈ s, a i^2) ≤ D^2) (ha' : (∑ i ∈ s, |a i|^128) ≤ E^128) :
    cost μ (linear s a F) ≤ varianceCost * (B*E + T*D) := by
  let Y : ι → Ω → ℝ := fun i z => a i * F i z
  have hy : ∀ i, MemLp (Y i) 128 μ := fun i => (hf.mem i).const_mul _
  have hx : iIndepFun Y μ := hi.comp (fun i x => a i * x) (by intro i;fun_prop)
  have hn : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (hf.measured i)
  have hw : ∀ i, (∫ z, Y i z ∂μ) = 0 := by
    intro i
    rw [show Y i = fun z => a i * F i z by rfl,integral_const_mul,hf.mean,mul_zero]
  have hv (i : ι) : (eLpNorm (Y i) 2 μ).toReal ≤ T * |a i| := by
    change (eLpNorm (a i • F i) 2 μ).toReal ≤ _
    rw [eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
      ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs,mul_comm T]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal ht (h₂ i)) (abs_nonneg _)
  refine variance_sum s (fun i => T * |a i|) hy hw hx hn hv
    (mul_nonneg hB he) (mul_nonneg ht hd) ?_ ?_
  · rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha' (pow_nonneg hB 128))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [Y]
    rw [cost_smul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cost_nn _ _) (hf.bound i) _)
      (pow_nonneg (abs_nonneg _) _)
  simp only [mul_pow,sq_abs,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

theorem one_variance (hf : Centered μ F B) (hB : 0 ≤ B) (ht : 0 ≤ T)
    (h₂ : ∀ i, eLpNorm (F i) 2 μ ≤ ENNReal.ofReal T) (hd : 0 ≤ D) (he : 0 ≤ E)
    (a : ι → ℝ) (ha : (∑ i ∈ s, a i^2) ≤ D^2) (ha' : (∑ i ∈ s, |a i|^128) ≤ E^128)
    (hi : iIndepFun (fun i : s => F i.1) μ) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal (varianceCost*(B*E + T*D)) := by
  have hp := varianceCost_pos
  refine (ENNReal.le_ofReal_iff_toReal_le (mem_linear s a hf.mem).2.ne (by positivity)).mpr ?_
  have hlin : linear s a F = linear Finset.univ (fun i : s => a i.1) (fun i : s => F i.1) :=
    funext fun z => (Finset.sum_coe_sort s (fun i => a i * F i z)).symm
  change cost μ (linear s a F) ≤ _
  rw [hlin]
  exact variance_linear _ _ hi (hf.pull _) hB ht (fun i => h₂ i.1) hd he
    ((Finset.sum_coe_sort s (fun i => a i^2)).trans_le ha)
    ((Finset.sum_coe_sort s (fun i => |a i|^128)).trans_le ha')

end Critical.Tangent.FreeSum
