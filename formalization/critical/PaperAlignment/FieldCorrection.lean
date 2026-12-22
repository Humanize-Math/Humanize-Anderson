import Critical.MeterDiagonal
import PaperAlignment.RulesVariation

/-! A calibrated reading along an actual path. Subtract the variation
caused solely by changing the measurement matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open Filter Set Topology Trajectory
open scoped ENNReal
set_option maxHeartbeats 560000

variable {F : StripPoint → ℝ} {a b V t z : ℝ} {u : Body}
  {γ : ℝ → StripPoint} {G : ℝ → ℝ}

theorem CorrectedRay.track (hr : CorrectedRay F (γ t) u z V)
    (hl : NearLip F (γ t)) (hf : HasDerivAt γ (direction u) t)
    (hg : HasDerivAt G z t) {r : ℝ} (hh : V < r) :
    ∀ᶠ s in 𝓝[>] t, dist (F (γ s)-G s) (F (γ t)-G t) ≤ r*(s-t) := by
  obtain ⟨C,hC,S,hS,hL⟩ := hl
  obtain ⟨w,hw,hw'⟩ := exists_between hh
  have hd : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,sub_self] using (continuousWithinAt_id (s:=Ioi t) (x:=t)).tendsto.sub_const t
    · filter_upwards [self_mem_nhdsWithin] with s h
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp h))
  have hs : Tendsto (fun s => γ t+(s-t) • direction u) (𝓝[>] t) (𝓝 (γ t)) := by
    simpa only [zero_smul,add_zero] using
      ((tendsto_nhdsWithin_iff.mp hd).1.smul_const (direction u)).const_add (γ t)
  have he := half_pos (sub_pos.mpr hw')
  filter_upwards [hd.eventually (hr w hw),hs.eventually hS,
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t))).eventually hS,
    tangent_error hf (div_pos he hC),tangent_error hg he] with s h₁ h₂ h₃ h₄ h₅
  have he' := (hL _ h₃ _ h₂).trans (mul_le_mul_of_nonneg_left h₄ hC.le)
  rw [← mul_assoc,mul_div_cancel₀ _ hC.ne',Real.dist_eq] at he'
  rw [Real.dist_eq,smul_eq_mul] at h₅
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp he',abs_le.mp h₅]

theorem corrected_slow
    (h : ∀ s ∈ Icc a b, NearLip F (γ s) ∧ ∃ v z,
      HasDerivAt γ (direction v) s ∧ HasDerivAt G z s ∧ CorrectedRay F (γ s) v z V) :
    Slow (fun s => F (γ s)-G s) a b V := by
  constructor
  · intro s hs
    obtain ⟨hl,_,_,hγ,hG,_⟩ := h s hs
    exact ((hl.continuousAt.comp hγ.continuousAt).sub hG.continuousAt).continuousWithinAt
  intro s hs r hr
  obtain ⟨hl,_,_,hγ,hG,hv⟩ := h s (Ico_subset_Icc_self hs)
  exact hv.track hl hγ hG hr

theorem reverse_variation {f : ℝ → ℝ} (h : Slow (fun s => f (-s)) (-b) (-a) V)
    (hv : 0 ≤ V) : eVariationOn f (Icc a b) ≤ ENNReal.ofReal (V*(b-a)) := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,w,hm,hw⟩
  change (∑ i ∈ Finset.range n, edist (f (w (i+1))) (f (w i))) ≤ _
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, V*(w (i+1)-w i) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := (h.subinterval (neg_le_neg (hw (i+1)).2)
        (neg_le_neg (hw i).1)).cost (neg_le_neg (hm (Nat.le_succ i)))
      simpa only [neg_neg,neg_sub_neg,dist_comm] using hh
    _ = V*(w n-w 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (hw n).2 (hw 0).1) hv

end Critical.Shield.Method.Vary
