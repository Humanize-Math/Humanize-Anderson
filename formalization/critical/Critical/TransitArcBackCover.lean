import Critical.TransitArcMassCut

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Filter MeasureTheory Set Topology

private theorem ae_unpiece {p : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → p (piece a b t)) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → p t := by
  let f := fun t : ℝ => t ∈ Ioo (0:ℝ) 1 → p (piece a b t)
  have he : ∀ᵐ t : ℝ, f (t*(b-a)⁻¹) := by
    rw [ae_iff]
    change volume ((· * (b-a)⁻¹) ⁻¹' {t | ¬ f t}) = 0
    rw [Real.volume_preimage_mul_right (inv_ne_zero (sub_pos.mpr hab).ne'),
      show volume {t | ¬ f t} = 0 from ae_iff.mp h,mul_zero]
  have hh := (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae he
  filter_upwards [hh] with t ht ht'
  change f ((t + -a)*(b-a)⁻¹) at ht
  rw [← sub_eq_add_neg,← div_eq_mul_inv] at ht
  have hp := sub_pos.mpr hab
  have hs : piece a b ((t-a)/(b-a)) = t := by
    rw [piece,div_mul_cancel₀ _ hp.ne']
    ring
  simpa only [hs] using ht ⟨div_pos (sub_pos.mpr ht'.1) hp,(div_lt_one hp).mpr
    (sub_lt_sub_right ht'.2 a)⟩

theorem ae_small_intervals {p : ℝ → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < b → b-a < ε →
      ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → p (piece a b t)) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → p t := by
  have he : ∀ᵐ t : ℝ, ∀ a b : ℚ, (a:ℝ) ∈ Icc (0:ℝ) 1 → (b:ℝ) ∈ Icc (0:ℝ) 1 →
      (b:ℝ)-a < ε → t ∈ Ioo (a:ℝ) b → p t := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hh : (a:ℝ) ∈ Icc (0:ℝ) 1 ∧ (b:ℝ) ∈ Icc (0:ℝ) 1 ∧
        (a:ℝ) < b ∧ (b:ℝ)-a < ε
    · obtain ⟨ha,hb,hab,he⟩ := hh
      filter_upwards [ae_unpiece hab (h _ ha _ hb hab he)] with t ht _ _ _
      exact ht
    filter_upwards with t ha hb he ht
    exact (hh ⟨ha,hb,ht.1.trans ht.2,he⟩).elim
  filter_upwards [he] with t ht hi
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (max_lt hi.1 (sub_lt_self t hε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ha
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_min hi.2 (by linarith only [h₂] : t < (a:ℝ)+ε))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hb'
  exact ht a b ⟨h₁.le,(ha'.trans hi.2).le⟩ ⟨(hi.1.trans hb).le,h₃.le⟩
    (by linarith only [h₄]) ⟨ha',hb⟩

end Critical.Shield.Method.Vary.Gauge
