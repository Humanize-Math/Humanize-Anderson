import Critical.AnnulusFreeVariancePair

/-! A two-moment Rosenthal inequality of order 128. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 420000
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ} {M T B D E : ℝ} {F : ι → Ω → ℝ}

private theorem variance_root (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hu : M^128 ≤ varianceCost * (B^128 + D^2 * M^126)) :
    M ≤ varianceCost * (B+D) := by
  rcases le_or_gt M (B+D) with h|h
  · exact h.trans (le_mul_of_one_le_left (add_nonneg hb hd) varianceCost_large)
  have hp := (add_nonneg hb hd).trans_lt h
  apply le_of_mul_le_mul_right _ (pow_pos hp 127)
  rw [← pow_succ',mul_assoc,add_mul]
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) varianceCost_pos.le)
  · rw [show (128:ℕ) = 127+1 from rfl,pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb ((le_add_of_nonneg_right hd).trans h.le) _) hb
  rw [sq,mul_assoc,show (127:ℕ) = 126+1 from rfl,pow_succ' M 126]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hb).trans h.le) (pow_nonneg hp.le _)) hd

variable [IsProbabilityMeasure μ]

theorem variance_sum (s : Finset ι) (V : ι → ℝ)
    (hf : ∀ i, MemLp (F i) 128 μ) (hc : ∀ i, (∫ z, F i z ∂μ) = 0)
    (hi : iIndepFun F μ) (hme : ∀ i, Measurable (F i))
    (ht : ∀ i, (eLpNorm (F i) 2 μ).toReal ≤ V i)
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hB : (∑ i ∈ s, cost μ (F i)^128) ≤ B^128)
    (hD : (∑ i ∈ s, V i^2) ≤ D^2) :
    cost μ (part F s) ≤ varianceCost * (B+D) := by
  classical
  obtain ⟨t,htt,hmax⟩ := Finset.exists_max_image s.powerset (fun u => cost μ (part F u))
    ⟨s,Finset.mem_powerset.mpr (Finset.Subset.refl s)⟩
  have hsub := Finset.mem_powerset.mp htt
  have hm := mem_part (μ:=μ) (F:=F) (s:=t) (fun i _ => hf i)
  let M := cost μ (part F t)
  refine (hmax _ (Finset.mem_powerset.mpr (Finset.Subset.refl s))).trans
    (variance_root hb hd ?_)
  have hsum : M^128 = ∑ i ∈ t, ∫ z, F i z * part F t z ^ 127 ∂μ := by
    rw [cost_power hm]
    rw [← integral_finset_sum t (f := fun i z => F i z * part F t z ^ 127)
      (fun i _ => integrable_pair (hf i) hm)]
    apply integral_congr_ae
    filter_upwards with z
    rw [← Finset.sum_mul]
    exact pow_succ' (part F t z) 127
  rw [hsum]
  refine le_trans (b := varianceCost*((∑ i ∈ t, cost μ (F i)^128)+
    (∑ i ∈ t, V i^2)*M^126)) ?_ ?_
  · rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hit
    let u := t.erase i
    have hu := Finset.Subset.trans (Finset.erase_subset i t) hsub
    have hy := mem_part (μ:=μ) (F:=F) (s:=u) (fun j _ => hf j)
    have he : ∀ z, part F t z - part F u z = F i z := by
      intro z
      exact sub_eq_of_eq_add' (Finset.sum_erase_add _ (fun j => F j z) hit).symm
    have hx : IndepFun (F i) (part F u) μ := by
      let G : (u → ℝ) → ℝ := fun y => ∑ j, y j
      have hG : Measurable G := by unfold G;fun_prop
      have hh := apart hi hme i (fun j : u => j.1) (fun j => (Finset.mem_erase.mp j.2).1) hG
      have heq : (fun z => G (fun j => F j.1 z)) = part F u :=
        funext fun z => Finset.sum_coe_sort u (fun j => F j z)
      rwa [heq] at hh
    obtain ⟨hc',hv⟩ := variance_pair (hf i) hy hx (hc i) (ht i)
      (hmax u (Finset.mem_powerset.mpr hu))
    exact (variance_mixed (hf i) hm hy he hc').trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) varianceCost_pos.le)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (cost_nn _ _) 126))) varianceCost_pos.le
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => pow_nonneg (cost_nn μ (F i)) _)).trans hB
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hD

end Critical.Tangent.FreeSum
