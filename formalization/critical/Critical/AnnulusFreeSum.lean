import Critical.AnnulusFreeMoment

/-! A homogeneous 128th moment inequality for real sums. A maximum over
subsets keeps the constants independent of both cardinality and scale. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 320000

private theorem difference {x s y : ℝ} (h : s-y=x) :
    x*s^127 - x*y^127 ≤ 127 * (x^2*s^126 + x^2*y^126) := by
  have hp := abs_pow_sub_pow_le s y 127
  rw [h] at hp
  have hq : max |s| |y| ^ 126 ≤ s^126+y^126 := by
    rcases le_total |s| |y| with hs|hs
    · rw [max_eq_right hs,(show Even (126:ℕ) by decide).pow_abs]
      exact le_add_of_nonneg_left ((show Even (126:ℕ) by decide).pow_nonneg _)
    rw [max_eq_left hs,(show Even (126:ℕ) by decide).pow_abs]
    exact le_add_of_nonneg_right ((show Even (126:ℕ) by decide).pow_nonneg _)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg x)).trans ?_
  norm_num
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |x| * 127)) (abs_nonneg x)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← sq,sq_abs]
  ring

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ}

theorem mixed_difference (hx : MemLp X 128 μ) (hs : MemLp S 128 μ)
    (hy : MemLp Y 128 μ) (he : ∀ z, S z - Y z = X z)
    (hc : (∫ z, X z * Y z ^ 127 ∂μ) = 0) :
    (∫ z, X z * S z ^ 127 ∂μ) ≤
      127 * (cost μ X ^ 2 * cost μ S ^ 126 + cost μ X ^ 2 * cost μ Y ^ 126) := by
  obtain ⟨h₁,h₂⟩ := mixed hx hs
  obtain ⟨h₃,h₄⟩ := mixed hx hy
  have hp := integral_mono ((integrable_pair hx hs).sub (integrable_pair hx hy))
    ((h₁.add h₃).const_mul 127) (fun z => difference (he z))
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_pair hx hs)
    (integrable_pair hx hy),hc,sub_zero,integral_const_mul,integral_add h₁ h₃] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) (by norm_num))

def part (F : ι → Ω → ℝ) (s : Finset ι) (z : Ω) : ℝ := ∑ i ∈ s, F i z

theorem mem_part {F : ι → Ω → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (F i) 128 μ) : MemLp (part F s) 128 μ :=
  memLp_finset_sum s hf

theorem centered_sum [DecidableEq ι] (F : ι → Ω → ℝ) (s : Finset ι)
    (hf : ∀ i ∈ s, MemLp (F i) 128 μ)
    (hc : ∀ t ⊆ s, ∀ i ∈ t, (∫ z, F i z * part F (t.erase i) z ^ 127 ∂μ) = 0) :
    cost μ (part F s) ^ 2 ≤ 254 * ∑ i ∈ s, cost μ (F i)^2 := by
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image s.powerset (fun u => cost μ (part F u))
    ⟨s,Finset.mem_powerset.mpr (Finset.Subset.refl s)⟩
  have hsub := Finset.mem_powerset.mp ht
  have hm := mem_part (μ:=μ) (F:=F) (s:=t) (fun i hi => hf i (hsub hi))
  let M := cost μ (part F t)
  have hM : 0 ≤ M := cost_nn _ _
  refine (pow_le_pow_left₀ (cost_nn _ _) (hmax _ (Finset.mem_powerset.mpr
    (Finset.Subset.refl s))) 2).trans ?_
  change M ^ 2 ≤ _
  rcases hM.eq_or_lt with hM|hM
  · rw [← hM,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hM 126)
  have hsum : M^2 * M^126 = ∑ i ∈ t, ∫ z, F i z * part F t z ^ 127 ∂μ := by
    rw [← pow_add,show 2+126 = (128:ℕ) by decide,cost_power hm]
    rw [← integral_finset_sum t (f := fun i z => F i z * part F t z ^ 127) (fun i hi => integrable_pair (hf i (hsub hi)) hm)]
    apply integral_congr_ae
    filter_upwards with z
    rw [← Finset.sum_mul]
    exact pow_succ' (part F t z) 127
  rw [hsum]
  refine le_trans (b := 254*(∑ i ∈ t, cost μ (F i)^2)*M^126) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (by norm_num)) (pow_nonneg hM.le 126))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h₁ := Finset.Subset.trans (Finset.erase_subset i t) hsub
  have h₂ := mem_part (μ:=μ) (F:=F) (s:=t.erase i) (fun j hj => hf j (h₁ hj))
  have hd : ∀ z, part F t z - part F (t.erase i) z = F i z := by
    intro z
    unfold part
    exact sub_eq_of_eq_add' (Finset.sum_erase_add _ _ hi).symm
  have hu : cost μ (part F (t.erase i))^126 ≤ M^126 :=
    pow_le_pow_left₀ (cost_nn _ _) (hmax _ (Finset.mem_powerset.mpr h₁)) _
  refine (mixed_difference (hf i (hsub hi)) hm h₂ hd (hc t hsub i hi)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 127)).trans_eq ?_
  change 127 * (cost μ (F i)^2 * M^126 + cost μ (F i)^2 * M^126) = _
  ring

end Critical.Tangent.FreeSum
