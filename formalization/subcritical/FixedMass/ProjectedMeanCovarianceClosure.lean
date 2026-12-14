import FixedMass.MeanRemainder

/-! Coupled Volterra bound for the projected mean and covariance of
§4.2, with a running envelope that allows screening jumps. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

private theorem integral_exp_neg_two_le (s : ℝ) :
    (∫ u in (0 : ℝ)..s,Real.exp (-2*u)) ≤ 1/2 := by
  have hC : Continuous (fun u : ℝ ↦ Real.exp (-2*u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h (u : ℝ) : HasDerivAt (fun v : ℝ ↦ -(1/2)*Real.exp (-2*v)) (Real.exp (-2*u)) u := by
    have h' := (((hasDerivAt_id u).const_mul (-2)).exp).const_mul (-(1/2 : ℝ))
    convert h' using 1
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ h u) (hC.intervalIntegrable _ _)]
  simp only [mul_zero,Real.exp_zero,mul_one,sub_neg_eq_add]
  nlinarith only [Real.exp_pos (-2*s)]

set_option maxHeartbeats 1300000 in
theorem projectedMeanCovariance_closure {f g : ℝ → ℝ} {S M δ₁ δ₂ J η K₁ K₂ C₁ C₂ Cq : ℝ}
    (hS : 0 ≤ S) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hJ : 0 ≤ J) (hη : 0 ≤ η)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq)
    (hSmall : Cq*M ≤ 1)
    (hf : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M) (hfI : IntervalIntegrable f volume 0 S)
    (hgI : IntervalIntegrable g volume 0 S)
    (hQ : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(f u)^2) volume 0 s)
    (hZ : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(η+K₂*f u)) volume 0 s)
    (hG : ∀ s ∈ Icc 0 S, g s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(η+K₂*f u)))
    (hF : ∀ s ∈ Icc 0 S, f s ≤ δ₁+C₁*(∫ u in (0 : ℝ)..s,g u)+K₁*(∫ u in (0 : ℝ)..s,f u)+
      Cq*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(f u)^2)) :
    let δ := δ₁+C₁*(δ₂/2+(J+C₂*η/2)*S)
    let K := K₁+C₁*(C₂*K₂/2)
    ∀ s ∈ Icc 0 S, f s ≤ 2*δ*Real.exp (2*K*s) ∧
      g s ≤ δ₂*Real.exp (-2*s)+J+C₂*(η+K₂*(2*δ*Real.exp (2*K*s)))/2 := by
  intro δ K
  let t (s : ℝ) := max 0 (min S s)
  let F (s : ℝ) := ⨆ u : Icc 0 (t s), f u.1
  have ht (s : ℝ) : t s ∈ Icc 0 S := ⟨le_max_left _ _,max_le hS (min_le_left _ _)⟩
  have ht' (s : ℝ) (hs : s ∈ Icc 0 S) : t s = s := by
    dsimp only [t]
    rw [min_eq_right hs.2,max_eq_right hs.1]
  have hB (s : ℝ) : BddAbove (range fun u : Icc 0 (t s) ↦ f u.1) :=
    ⟨M,forall_mem_range.mpr fun u ↦ (hf u (Icc_subset_Icc_right (ht s).2 u.2)).2⟩
  have hFge (s u : ℝ) (hu : u ∈ Icc 0 (t s)) : f u ≤ F s := le_ciSup (hB s) ⟨u,hu⟩
  have hFM (s : ℝ) : 0 ≤ F s ∧ F s ≤ M := by
    haveI : Nonempty (Icc 0 (t s)) := ⟨⟨0,le_rfl,(ht s).1⟩⟩
    exact ⟨(hf 0 ⟨le_rfl,hS⟩).1.trans (hFge s 0 ⟨le_rfl,(ht s).1⟩),
      ciSup_le fun u ↦ (hf u (Icc_subset_Icc_right (ht s).2 u.2)).2⟩
  have hMon : Monotone F := by
    intro u v huv
    haveI : Nonempty (Icc 0 (t u)) := ⟨⟨0,le_rfl,(ht u).1⟩⟩
    exact ciSup_le fun s ↦ hFge v s (Icc_subset_Icc_right
      (max_le_max_left _ (min_le_min_left _ huv)) s.2)
  have hFI (s : ℝ) : IntervalIntegrable F volume 0 s := hMon.intervalIntegrable
  have hfSmall (s : ℝ) (hs : s ∈ Icc 0 S) : IntervalIntegrable f volume 0 s :=
    hfI.mono_set (by rw [uIcc_of_le hs.1,uIcc_of_le hS]; exact Icc_subset_Icc_right hs.2)
  have hgSmall (s : ℝ) (hs : s ∈ Icc 0 S) : IntervalIntegrable g volume 0 s :=
    hgI.mono_set (by rw [uIcc_of_le hs.1,uIcc_of_le hS]; exact Icc_subset_Icc_right hs.2)
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 S) (u : ℝ) (hu : u ∈ Icc 0 s) : f u ≤ F s :=
    hFge s u (by rwa [ht' s hs])
  have hKernel (s : ℝ) : Continuous (fun u : ℝ ↦ Real.exp (-2*(s-u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hGsup (s : ℝ) (hs : s ∈ Icc 0 S) :
      g s ≤ δ₂*Real.exp (-2*s)+J+C₂*(η+K₂*F s)/2 := by
    have hPos : 0 ≤ η+K₂*F s := add_nonneg hη (mul_nonneg hK₂ (hFM s).1)
    have h := intervalIntegral.integral_mono_on hs.1 (hZ s hs)
      (((hKernel s).mul continuous_const).intervalIntegrable _ _) fun u hu ↦
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (hFbound s hs u hu) hK₂) _)
        (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right (integral_exp_decay_le (s := s) (α := 2) (by norm_num)) hPos)
    refine (hG s hs).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hh hC₂) _).trans_eq ?_)
    ring
  have hGint (v s : ℝ) (hs : s ∈ Icc 0 S) (hv : v ∈ Icc 0 s) :
      (∫ u in (0 : ℝ)..v,g u) ≤ δ₂/2+(J+C₂*η/2)*S+(C₂*K₂/2)*(∫ u in (0 : ℝ)..s,F u) := by
    have hvS := Icc_subset_Icc_right hs.2 hv
    let A (u : ℝ) := δ₂*Real.exp (-2*u)
    let B := J+C₂*η/2
    let D := C₂*K₂/2
    have hA : IntervalIntegrable A volume 0 v :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 v := intervalIntegrable_const
    have hD : IntervalIntegrable (fun u ↦ D*F u) volume 0 v := (hFI v).const_mul _
    have h := intervalIntegral.integral_mono_on hv.1 (hgSmall v hvS) ((hA.add hB).add hD) fun u hu ↦
      (hGsup u (Icc_subset_Icc_right hvS.2 hu)).trans_eq (by dsimp only [A,B,D]; ring)
    rw [intervalIntegral.integral_add (hA.add hB) hD,intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul] at h
    rw [intervalIntegral.integral_const_mul] at h
    have hAI : δ₂*(∫ u in (0 : ℝ)..v,Real.exp (-2*u)) ≤ δ₂/2 := by
      exact (mul_le_mul_of_nonneg_left (integral_exp_neg_two_le v) hδ₂).trans_eq (by ring)
    have hBI : v*B ≤ B*S := (mul_le_mul_of_nonneg_right hvS.2
      (add_nonneg hJ (div_nonneg (mul_nonneg hC₂ hη) (by norm_num)))).trans_eq (mul_comm _ _)
    have hDI : D*(∫ u in (0 : ℝ)..v,F u) ≤ D*(∫ u in (0 : ℝ)..s,F u) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
        (.of_forall fun u ↦ (hFM u).1) (hFI s)) (div_nonneg (mul_nonneg hC₂ hK₂) (by norm_num))
    exact h.trans (add_le_add (add_le_add hAI hBI) hDI)
  have hQuad (v s : ℝ) (hs : s ∈ Icc 0 S) (hv : v ∈ Icc 0 s) :
      Cq*(∫ u in (0 : ℝ)..v,Real.exp (-2*(v-u))*(f u)^2) ≤ 1/2*F s := by
    have hvS := Icc_subset_Icc_right hs.2 hv
    have h := intervalIntegral.integral_mono_on hv.1 (hQ v hvS)
      (((hKernel v).mul continuous_const).intervalIntegrable _ _) fun u hu ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf u (Icc_subset_Icc_right hvS.2 hu)).1
        (hFbound s hs u (Icc_subset_Icc_right hv.2 hu)) 2) (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right (integral_exp_decay_le (s := v) (α := 2) (by norm_num)) (sq_nonneg _))
    have hb : Cq*F s ≤ 1 := (mul_le_mul_of_nonneg_left (hFM s).2 hCq).trans hSmall
    exact (mul_le_mul_of_nonneg_left hh hCq).trans (by
      have h := mul_le_mul_of_nonneg_right hb (hFM s).1
      nlinarith only [h])
  have hEnvelope (s : ℝ) (hs : s ∈ Icc 0 S) :
      F s ≤ δ+K*(∫ u in (0 : ℝ)..s,F u)+1/2*F s := by
    haveI : Nonempty (Icc 0 (t s)) := ⟨⟨0,le_rfl,(ht s).1⟩⟩
    apply ciSup_le
    intro v
    have hv : v.1 ∈ Icc 0 s := by simpa only [ht' s hs] using v.2
    have hvS := Icc_subset_Icc_right hs.2 hv
    have hFint := (intervalIntegral.integral_mono_on hv.1 (hfSmall v.1 hvS) (hFI v.1)
      (fun u hu ↦ hFbound u (Icc_subset_Icc_right hvS.2 hu) u ⟨hu.1,le_rfl⟩)).trans
      (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 (.of_forall fun u ↦ (hFM u).1) (hFI s))
    refine (hF v.1 hvS).trans ((add_le_add (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_left (hGint v.1 s hs hv) hC₁) δ₁)
      (mul_le_mul_of_nonneg_left hFint hK₁)) (hQuad v.1 s hs hv)).trans_eq ?_)
    dsimp only [δ,K]
    ring
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hh := integral_error_le_exp hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) (hFI S) (fun u _ ↦ (hFM u).1)
    (fun s hs ↦ by
      calc
        _ ≤ 2*(δ+K*(∫ u in (0 : ℝ)..s,F u)) := by
          calc
            F s = 2*(F s-1/2*F s) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left ((sub_le_iff_le_add).2 (hEnvelope s hs)) (by norm_num)
        _ = _ := by ring)
  intro s hs
  refine ⟨(hFbound s hs s ⟨hs.1,le_rfl⟩).trans (hh s hs), (hGsup s hs).trans ?_⟩
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (hh s hs) hK₂) _) hC₂) (by norm_num)) _

end FixedMass
