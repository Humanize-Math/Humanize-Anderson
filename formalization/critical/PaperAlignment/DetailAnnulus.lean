import Critical.AnnulusFreeArray
import Mathlib.Algebra.GeomSum

/-! The sharper order-128 constants of Appendix B.4.
Pair the two mixed powers before applying Hölder and the maximal-subset argument.
The independent-row step follows the same construction as AnnulusFreeArray. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option maxHeartbeats 550000

private theorem swap_powers (s y : ℝ) (i j : ℕ) :
    s^i*y^j + y^i*s^j ≤ |s|^(i+j)+|y|^(i+j) := by
  refine (add_le_add (le_abs_self _) (le_abs_self _)).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_pow,pow_add,pow_add]
  rcases le_total |s| |y| with h|h
  · have hi := pow_le_pow_left₀ (abs_nonneg _) h i
    have hj := pow_le_pow_left₀ (abs_nonneg _) h j
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  · have hi := pow_le_pow_left₀ (abs_nonneg _) h i
    have hj := pow_le_pow_left₀ (abs_nonneg _) h j
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]

theorem difference_half {x s y : ℝ} (h : s-y=x) :
    x*s^127 - x*y^127 ≤ (127/2) * (x^2*s^126 + x^2*y^126) := by
  let S (a b : ℝ) := ∑ i ∈ range 127, a^i*b^(127-1-i)
  have he : S s y = S y s := geom_sum₂_comm _ _ _
  have ht : S s y + S y s ≤ ∑ _i ∈ range 127, (s^126+y^126) := by
    unfold S
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hu := swap_powers s y i (127-1-i)
    rw [show i+(127-1-i)=126 by omega, (show Even (126:ℕ) by decide).pow_abs,
      (show Even (126:ℕ) by decide).pow_abs] at hu
    exact hu
  rw [sum_const,card_range,nsmul_eq_mul,← he] at ht
  push_cast at ht
  have hb : S s y ≤ 127/2*(s^126+y^126) := by linarith only [ht]
  have hid : x*s^127-x*y^127 = x^2*S s y := by
    rw [← mul_sub,← geom_sum₂_mul,h]
    change x*(S s y*x) = _
    ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg x)).trans_eq (by ring)

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ}

private theorem mixed_half (hx : MemLp X 128 μ) (hs : MemLp S 128 μ)
    (hy : MemLp Y 128 μ) (he : ∀ z, S z - Y z = X z)
    (hc : (∫ z, X z * Y z ^ 127 ∂μ) = 0) :
    (∫ z, X z * S z ^ 127 ∂μ) ≤
      (127/2) * (cost μ X ^ 2 * cost μ S ^ 126 + cost μ X ^ 2 * cost μ Y ^ 126) := by
  obtain ⟨h₁,h₂⟩ := mixed hx hs
  obtain ⟨h₃,h₄⟩ := mixed hx hy
  have hp := integral_mono ((integrable_pair hx hs).sub (integrable_pair hx hy))
    ((h₁.add h₃).const_mul (127/2)) (fun z => difference_half (he z))
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_pair hx hs)
    (integrable_pair hx hy),hc,sub_zero,integral_const_mul,integral_add h₁ h₃] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) (by norm_num))

theorem centered_sum_127 [DecidableEq ι] (F : ι → Ω → ℝ) (s : Finset ι)
    (hf : ∀ i ∈ s, MemLp (F i) 128 μ)
    (hc : ∀ t ⊆ s, ∀ i ∈ t, (∫ z, F i z * part F (t.erase i) z ^ 127 ∂μ) = 0) :
    cost μ (part F s) ^ 2 ≤ 127 * ∑ i ∈ s, cost μ (F i)^2 := by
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
  refine le_trans (b := 127*(∑ i ∈ t, cost μ (F i)^2)*M^126) ?_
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
  refine (mixed_half (hf i (hsub hi)) hm h₂ hd (hc t hsub i hi)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 127/2)).trans_eq ?_
  change (127/2) * (cost μ (F i)^2 * M^126 + cost μ (F i)^2 * M^126) = _
  ring

variable {F : ι → Ω → ℝ}

theorem linear_bound_127 (s : Finset ι) (a : ι → ℝ) (hf : iIndepFun F μ)
    (hm : ∀ i, Measurable (F i)) (hp : ∀ i, MemLp (F i) 128 μ)
    (hc : ∀ i, (∫ z, F i z ∂μ) = 0) :
    cost μ (linear s a F) ^ 2 ≤ 127 * ∑ i ∈ s, a i ^ 2 * cost μ (F i) ^ 2 := by
  classical
  let Y : ι → Ω → ℝ := fun i z => a i * F i z
  have hy : ∀ i, MemLp (Y i) 128 μ := fun i => (hp i).const_mul _
  have hx : iIndepFun Y μ := hf.comp (fun i x => a i * x) (by intro i;fun_prop)
  have hn : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (hm i)
  have hw : ∀ i, (∫ z, Y i z ∂μ) = 0 := by
    intro i
    rw [show Y i = fun z => a i * F i z by rfl,integral_const_mul,hc, mul_zero]
  have hcancel (t : Finset ι) (_ : t ⊆ s) (i : ι) (_ : i ∈ t) :
      (∫ z, Y i z * part Y (t.erase i) z ^ 127 ∂μ) = 0 := by
    let u := t.erase i
    let G : (u → ℝ) → ℝ := fun y => (∑ j, y j)^127
    have hG : Measurable G := by unfold G;fun_prop
    have hv : IndepFun (Y i) (fun z => part Y u z ^ 127) μ := by
      have hh := apart hx hn i (fun j : u => j.1) (fun j => (Finset.mem_erase.mp j.2).1) hG
      have hsum : (fun z => G (fun j => Y j.1 z)) = (fun z => part Y u z ^ 127) := by
        funext z
        exact congrArg (fun x : ℝ => x ^ 127) (Finset.sum_coe_sort u (fun j => Y j z))
      rw [hsum] at hh
      exact hh
    have hq : AEStronglyMeasurable (fun z => part Y u z ^ 127) μ :=
      ((mem_part (F:=Y) (s:=u) (fun j _ => hy j)).1.aemeasurable.pow_const (127:ℕ)).aestronglyMeasurable
    rw [hv.integral_mul' (hy i).1 hq,hw,zero_mul]
  have hh := centered_sum_127 Y s (fun i _ => hy i) hcancel
  simpa only [part,Y,linear,cost_smul,mul_pow,sq_abs] using hh

variable {κ : Type*} {F : ι ⊕ κ → Ω → ℝ}
  (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ)

theorem pair_weighted_127 (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i))
    (hp : ∀ i, MemLp (F i) 128 μ) (hc : ∀ i, (∫ z, F i z ∂μ) = 0) :
    cost μ (two s t a F) ^ 2 ≤
      127^2 * ∑ i ∈ s, cost μ (F (.inl i))^2 * ∑ j ∈ t, a i j^2 * cost μ (F (.inr j))^2 := by
  classical
  have hrow := row_mem_cost t a hf hm hp
  have hcancel (u : Finset ι) (_ : u ⊆ s) (i : ι) (_ : i ∈ u) :
      (∫ z, row t a F i z * part (row t a F) (u.erase i) z ^ 127 ∂μ) = 0 := by
    let l := u.erase i
    have hu := cross_indep l t a hf hm i (by simp [l])
    have h₁ := (mem_part (F:=row t a F) (s:=l) (fun j _ => (hrow j).1)).1
    have h₂ := (line_meas t a hm i).aestronglyMeasurable (μ:=μ)
    have h₃ := h₂.mul (h₁.aemeasurable.pow_const (127:ℕ)).aestronglyMeasurable
    simp_rw [row,mul_assoc]
    exact (hu.integral_mul' (hp _).1 h₃).trans (by rw [hc,zero_mul])
  refine (centered_sum_127 (row t a F) s (fun i _ => (hrow i).1) hcancel).trans ?_
  have hi : Function.Injective (Sum.inr : κ → ι ⊕ κ) := fun _ _ he => Sum.inr.inj he
  rw [sq (127:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [(hrow i).2,mul_pow, mul_left_comm (127:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (linear_bound_127 t (a i) (hf.precomp hi) (fun j => hm _) (fun j => hp _) (fun j => hc _))
    (sq_nonneg _)

end Critical.Tangent.FreeSum
