import PaperAlignment.FiniteFourierTriangle

/-! Splitting the time integral at 1 and at the cutoff without taking
a difference of two logarithmically divergent integrals. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set
set_option maxHeartbeats 610000
variable {T : ℝ} {a b : ℝ → ℝ} {c : ℝ}

theorem cap_integrable {S : Set ℝ} (hT : 1 ≤ T) (hp : S ⊆ Ioi 0)
    (hs : MeasurableSet S) (hf : IntegrableOn a S) :
    IntegrableOn (fun t => cap T t * a t) S := by
  refine hf.norm.mono' (((cap_measurable T).aestronglyMeasurable).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  have hh := cap_range (zero_lt_one.trans_le hT) (hp ht)
  rw [norm_mul,Real.norm_of_nonneg hh.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hh.2

theorem top_split (hT : 1 ≤ T) (hf : IntegrableOn b (Ioi 1)) :
    (∫ t in Ioi 1, b t) - (∫ t in Ioc 1 (2*T), cap T t * b t) =
       ∫ t in Ioi T, (1-cap T t) * b t := by
  have ha := cap_integrable hT (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi hf
  have hh : IntegrableOn (fun t => b t - cap T t * b t) (Ioi 1) := hf.sub ha
  have he : (∫ t in Ioi 1, cap T t * b t) = ∫ t in Ioc 1 (2*T), cap T t * b t := by
    have hu : 1 ≤ 2*T := by linarith
    have h₁ := ha.mono_set (show Ioc 1 (2*T) ⊆ Ioi (1:ℝ) from fun _ h => h.1)
    have h₂ := ha.mono_set (Ioi_subset_Ioi hu)
    have hz : (∫ t in Ioi (2*T), cap T t * b t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [cap_zero (zero_lt_one.trans_le hT) ht,zero_mul]
    rw [← Ioc_union_Ioi_eq_Ioi hu,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      h₁ h₂,hz,add_zero]
  have h₃ := hh.mono_set (show Ioc 1 T ⊆ Ioi (1:ℝ) from fun _ h => h.1)
  have h₄ := hh.mono_set (Ioi_subset_Ioi hT)
  have hz : (∫ t in Ioc 1 T, b t - cap T t * b t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [cap_one ht.2,one_mul,sub_self]
  rw [←he,←integral_sub hf ha,←Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₃ h₄,hz,zero_add]
  simp only [sub_mul,one_mul]

theorem time_split (hT : 1 ≤ T)
    (ha : IntegrableOn a (Ioc 0 (2*T))) (hb : IntegrableOn b (Ioi 1))
    (h : ∀ t > 0, a t + b t = c*t⁻¹) :
    (∫ t in Ioc 0 (2*T), cap T t * a t) =
      ((∫ t in Ioc 0 1, a t) - ∫ t in Ioi 1, b t) +
      c*(Real.log T+(1-Real.log 2)) + ∫ t in Ioi T, (1-cap T t)*b t := by
  have hu : 1 ≤ 2*T := by linarith
  have h₀ := cap_integrable hT (show Ioc 0 (2*T) ⊆ Ioi (0:ℝ) from fun _ h => h.1)
    measurableSet_Ioc ha
  have h₁ := h₀.mono_set (Ioc_subset_Ioc le_rfl hu)
  have h₂ := h₀.mono_set (Ioc_subset_Ioc zero_le_one le_rfl)
  have h₃ := (cap_integrable hT (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi hb).mono_set
    (show Ioc 1 (2*T) ⊆ Ioi (1:ℝ) from fun _ h => h.1)
  have he : (∫ t in Ioc 0 1, cap T t * a t) = ∫ t in Ioc 0 1, a t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [cap_one (ht.2.trans hT),one_mul]
  have hm : (∫ t in Ioc 1 (2*T), cap T t * a t) + (∫ t in Ioc 1 (2*T), cap T t * b t)
      = c*(Real.log T+(1-Real.log 2)) := by
    rw [←cap_log hT,←integral_const_mul,←integral_add h₂ h₃]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [←mul_add,h t (zero_lt_one.trans ht.1)]
    ring
  rw [←top_split hT hb,←Ioc_union_Ioc_eq_Ioc zero_le_one hu,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂,he,←hm]
  ring

end Critical.TwoLoop.Return.FinitePart
