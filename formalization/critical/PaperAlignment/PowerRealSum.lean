import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperAlignment.PowerRealMoment

noncomputable section
namespace Critical.Tangent.FreeSum.RealOrder
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 580000

variable {q : ℝ}

private theorem difference {x s y : ℝ} (h : s-y=x) :
    x*test q s - x*test q y ≤ (oddPower q) * (x^2*‖s‖^(lower q) + x^2*‖y‖^(lower q)) := by
  let m := max |s| |y|
  let k := lower q
  have hm : 0 ≤ m := (abs_nonneg s).trans (le_max_left ..)
  have hk : 1 ≤ k := by unfold k lower;linarith only [abs_nonneg q]
  have hk₀ := zero_lt_one.trans_le hk
  have hp₀ := odd_pos q
  have hu : |s|^k ≤ m^k := Real.rpow_le_rpow (abs_nonneg _) (le_max_left ..) hk₀.le
  have hq : m^k ≤ |s|^k+|y|^k := by
    unfold m
    rcases le_total |s| |y| with hs|hs
    · rw [max_eq_right hs]; exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left hs]; exact le_add_of_nonneg_right (by positivity)
  have hp : abs (|s|^k - |y|^k) ≤ abs (|s| - |y|) * k * m^(k-1) := by
    have hh := (convex_Icc 0 m).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun a : ℝ => a^k) (f':=fun a => k*a^(k-1)) (C:=k*m^(k-1))
      (fun a _ => (Real.hasDerivAt_rpow_const (.inr hk)).hasDerivWithinAt)
      (fun a ha => by
        rw [Real.norm_of_nonneg (mul_nonneg hk₀.le (Real.rpow_nonneg ha.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1 ha.2 (sub_nonneg.mpr hk)) hk₀.le)
      (x:=|y|) (y:=|s|) ⟨abs_nonneg _,le_max_right ..⟩ ⟨abs_nonneg _,le_max_left ..⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hh
    exact hh.trans_eq (by ring)
  have hd := abs_abs_sub_abs_le s y
  rw [h] at hd
  have hb : |test q s - test q y| ≤ |x| * (oddPower q:ℝ) * m^k := by
    have hl : m^(k-1)*m = m^k := by
      conv => lhs;rhs;rw [← Real.rpow_one m]
      rw [← Real.rpow_add_of_nonneg hm (sub_nonneg.mpr hk) zero_le_one,sub_add_cancel]
    calc
      _ = |x * |s|^k + (|s|^k-|y|^k) * y| := by
        rw [← h]
        unfold test k
        congr 1;ring
      _ ≤ |x * |s|^k| + |(|s|^k-|y|^k) * y| := abs_add_le .. 
      _ ≤ |x| * m^k + (|x| * k * m^(k-1)) * m := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^k),abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul (hp.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)))
            (le_max_right ..) (abs_nonneg _) (by positivity))
      _ = _ := by
        rw [mul_assoc (|x| * k),hl,oddPower]
        unfold k; ring
  rw [←mul_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg x)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |x| * (oddPower q))) (abs_nonneg x)).trans_eq ?_
  rw [←mul_assoc, ←mul_assoc,←sq,sq_abs]
  unfold k;ring

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ}

theorem mixed_difference (hx : MemLp X (order q) μ) (hs : MemLp S (order q) μ)
    (hy : MemLp Y (order q) μ) (he : ∀ z, S z - Y z = X z)
    (hc : (∫ z, X z * test q (Y z) ∂μ) = 0) :
    (∫ z, X z * test q (S z) ∂μ) ≤
      (oddPower q) * (cost q μ X ^ 2 * cost q μ S ^ (lower q) + cost q μ X ^ 2 * cost q μ Y ^ (lower q)) := by
  obtain ⟨h₁,h₂⟩ := mixed hx hs
  obtain ⟨h₃,h₄⟩ := mixed hx hy
  have hp := integral_mono ((integrable_pair hx hs).sub (integrable_pair hx hy))
    ((h₁.add h₃).const_mul (oddPower q)) (fun z => difference (q:=q) (he z))
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_pair hx hs)
    (integrable_pair hx hy),hc,sub_zero,integral_const_mul,integral_add h₁ h₃] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) (odd_pos q).le)

theorem mem_part {F : ι → Ω → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (F i) (order q) μ) : MemLp (part F s) (order q) μ :=
  memLp_finset_sum s hf

theorem centered_sum [DecidableEq ι] (F : ι → Ω → ℝ) (s : Finset ι)
    (hf : ∀ i ∈ s, MemLp (F i) (order q) μ)
    (hc : ∀ t ⊆ s, ∀ i ∈ t, (∫ z, F i z * test q (part F (t.erase i) z) ∂μ) = 0) :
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
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hM (lower q))
  have hsum : M^2 * M^(lower q) = ∑ i ∈ t, ∫ z, F i z * test q (part F t z) ∂μ := by
    rw [←Real.rpow_two,←Real.rpow_add hM,
      show 2+(lower q) = power q by unfold power oddPower;ring,cost_power hm]
    rw [← integral_finset_sum t (f := fun i z => F i z * test q (part F t z)) (fun i hi => integrable_pair (hf i (hsub hi)) hm)]
    apply integral_congr_ae
    filter_upwards with z
    rw [← Finset.sum_mul]
    exact test_order q (part F t z)
  rw [hsum]
  refine le_trans (b := (coeff q)*(∑ i ∈ t, cost q μ (F i)^2)*M^(lower q)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (coeff_nn q)) (Real.rpow_nonneg hM.le (lower q)))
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
    Real.rpow_le_rpow (cost_nn q _ _) (hmax _ (Finset.mem_powerset.mpr h₁)) (lower_pos q).le
  refine (mixed_difference (hf i (hsub hi)) hm h₂ hd (hc t hsub i hi)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (odd_pos q).le).trans_eq ?_
  change (oddPower q) * (cost q μ (F i)^2 * M^(lower q) + cost q μ (F i)^2 * M^(lower q)) = _
  unfold coeff
  ring

end Critical.Tangent.FreeSum.RealOrder




