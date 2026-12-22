import PaperAlignment.PowerOrderMoment

noncomputable section
namespace Critical.Tangent.FreeSum.Order
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 580000

variable {q : ℕ}

private theorem difference {x s y : ℝ} (h : s-y=x) :
    x*s^(oddPower q) - x*y^(oddPower q) ≤ (oddPower q) * (x^2*s^(lower q) + x^2*y^(lower q)) := by
  have hp := abs_pow_sub_pow_le s y (oddPower q)
  rw [h] at hp
  have hq : max |s| |y| ^ (lower q) ≤ s^(lower q)+y^(lower q) := by
    rcases le_total |s| |y| with hs|hs
    · rw [max_eq_right hs,(lower_even q).pow_abs]
      exact le_add_of_nonneg_left ((lower_even q).pow_nonneg _)
    rw [max_eq_left hs,(lower_even q).pow_abs]
    exact le_add_of_nonneg_right ((lower_even q).pow_nonneg _)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg x)).trans ?_
  change |x| * (|x| * (oddPower q:ℝ) * max |s| |y| ^ lower q) ≤ _
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |x| * (oddPower q))) (abs_nonneg x)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← sq,sq_abs]
  ring

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ}

theorem mixed_difference (hx : MemLp X (order q) μ) (hs : MemLp S (order q) μ)
    (hy : MemLp Y (order q) μ) (he : ∀ z, S z - Y z = X z)
    (hc : (∫ z, X z * Y z ^ (oddPower q) ∂μ) = 0) :
    (∫ z, X z * S z ^ (oddPower q) ∂μ) ≤
      (oddPower q) * (cost q μ X ^ 2 * cost q μ S ^ (lower q) + cost q μ X ^ 2 * cost q μ Y ^ (lower q)) := by
  obtain ⟨h₁,h₂⟩ := mixed hx hs
  obtain ⟨h₃,h₄⟩ := mixed hx hy
  have hp := integral_mono ((integrable_pair hx hs).sub (integrable_pair hx hy))
    ((h₁.add h₃).const_mul (oddPower q)) (fun z => difference (q:=q) (he z))
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_pair hx hs)
    (integrable_pair hx hy),hc,sub_zero,integral_const_mul,integral_add h₁ h₃] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) (by positivity))

theorem mem_part {F : ι → Ω → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (F i) (order q) μ) : MemLp (part F s) (order q) μ :=
  memLp_finset_sum s hf

theorem centered_sum [DecidableEq ι] (F : ι → Ω → ℝ) (s : Finset ι)
    (hf : ∀ i ∈ s, MemLp (F i) (order q) μ)
    (hc : ∀ t ⊆ s, ∀ i ∈ t, (∫ z, F i z * part F (t.erase i) z ^ (oddPower q) ∂μ) = 0) :
    cost q μ (part F s) ^ 2 ≤ (coeff q) * ∑ i ∈ s, cost q μ (F i)^2 := by
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image s.powerset (fun u => cost q μ (part F u))
    ⟨s,Finset.mem_powerset.mpr (Finset.Subset.refl s)⟩
  have hsub := Finset.mem_powerset.mp ht
  have hm := mem_part (μ:=μ) (F:=F) (s:=t) (fun i hi => hf i (hsub hi))
  let M := cost q μ (part F t)
  have hM : 0 ≤ M := cost_nn q _ _
  refine (pow_le_pow_left₀ (cost_nn q _ _) (hmax _ (Finset.mem_powerset.mpr
    (Finset.Subset.refl s))) 2).trans ?_
  change M ^ 2 ≤ _
  rcases hM.eq_or_lt with hM|hM
  · rw [← hM,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (coeff_nn q) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hM (lower q))
  have hsum : M^2 * M^(lower q) = ∑ i ∈ t, ∫ z, F i z * part F t z ^ (oddPower q) ∂μ := by
    rw [← pow_add,show 2+(lower q) = ((order q):ℕ) by unfold order oddPower; omega,cost_power hm]
    rw [← integral_finset_sum t (f := fun i z => F i z * part F t z ^ (oddPower q)) (fun i hi => integrable_pair (hf i (hsub hi)) hm)]
    apply integral_congr_ae
    filter_upwards with z
    rw [← Finset.sum_mul]
    exact pow_succ' (part F t z) (oddPower q)
  rw [hsum]
  refine le_trans (b := (coeff q)*(∑ i ∈ t, cost q μ (F i)^2)*M^(lower q)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (coeff_nn q)) (pow_nonneg hM.le (lower q)))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h₁ := Finset.Subset.trans (Finset.erase_subset i t) hsub
  have h₂ := mem_part (μ:=μ) (F:=F) (s:=t.erase i) (fun j hj => hf j (h₁ hj))
  have hd : ∀ z, part F t z - part F (t.erase i) z = F i z := by
    intro z
    unfold part
    exact sub_eq_of_eq_add' (Finset.sum_erase_add _ _ hi).symm
  have hu : cost q μ (part F (t.erase i))^(lower q) ≤ M^(lower q) :=
    pow_le_pow_left₀ (cost_nn q _ _) (hmax _ (Finset.mem_powerset.mpr h₁)) _
  refine (mixed_difference (hf i (hsub hi)) hm h₂ hd (hc t hsub i hi)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (by positivity : (0:ℝ) ≤ (oddPower q))).trans_eq ?_
  change (oddPower q) * (cost q μ (F i)^2 * M^(lower q) + cost q μ (F i)^2 * M^(lower q)) = _
  unfold coeff
  ring

end Critical.Tangent.FreeSum.Order


