import FixedMass.PhysicalMarkedResponseReference

/-! Replacing the actual covariance in the marked drift by its reference
costs the time-integrated covariance error and keeps the true jumps. -/

open Filter Function MeasureTheory Set
open scoped BigOperators Interval FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem marked_response_reference_of_covariance_le (n : ℕ) {time : ℕ → ℝ}
    (hMon : Monotone time) (hZero : time 0=0)
    {g κ D J : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*time n)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (b j E : ℕ → ℝ → ℂ)
    (hb : ∀ i < n, ContinuousOn (b i) (Icc (time i) (time (i+1))))
    (hj : ∀ i < n, ContinuousOn (j i) (Icc (time i) (time (i+1))))
    (hI : ∀ i < n, IntervalIntegrable (E i) volume (time i) (time (i+1)))
    (hjd : ∀ i < n, ∀ s ∈ Ioo (time i) (time (i+1)),
      HasDerivAt (j i) (2*(heatContractionConstant:ℂ)*b i s*j i s+E i s) s)
    (hCov : ∀ i < n, ∀ s ∈ Icc (time i) (time (i+1)),
      ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D)
    (hBound : ∀ i < n, ∀ s ∈ Icc (time i) (time (i+1)), ‖j i s‖ ≤ J) :
    ‖j n (time n)-((1-rgCoefficient*g^2*time n)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+(∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        (∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖)+
        2*heatContractionConstant*D*J*time n) := by
  let c := 2*heatContractionConstant
  have hc : 0 ≤ c := mul_nonneg (by norm_num) heatContractionConstant_pos.le
  let b₀ (s : ℝ) : ℝ := g^2/(1-rgCoefficient*g^2*s)
  let Δ (i : ℕ) (s : ℝ) : ℂ := (c:ℂ)*(b i s-(b₀ s:ℂ))*j i s
  let F (i : ℕ) := E i+Δ i
  have hd : 0 ≤ rgCoefficient*g^2 := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (mul_nonneg (by norm_num) heatContractionConstant_pos.le) (sq_nonneg _)
  have hDen (s : ℝ) (hs : s ≤ time n) : 0 < 1-rgCoefficient*g^2*s :=
    hκ.trans_le (hMargin.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hd) _))
  have hDen' (i : ℕ) (hi : i < n) (s : ℝ) (hs : s ∈ Icc (time i) (time (i+1))) :
      0 < 1-rgCoefficient*g^2*s := hDen s (hs.2.trans (hMon (Nat.succ_le_of_lt hi)))
  have hbc (i : ℕ) (hi : i < n) : ContinuousOn b₀ (Icc (time i) (time (i+1))) := by
    unfold b₀
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun s hs => (hDen' i hi s hs).ne')
  have hΔ (i : ℕ) (hi : i < n) : ContinuousOn (Δ i) (Icc (time i) (time (i+1))) :=
    (continuousOn_const.mul ((hb i hi).sub (Complex.continuous_ofReal.comp_continuousOn (hbc i hi)))).mul (hj i hi)
  have hΔI (i : ℕ) (hi : i < n) : IntervalIntegrable (Δ i) volume (time i) (time (i+1)) :=
    (hΔ i hi).intervalIntegrable_of_Icc (hMon (Nat.le_succ i))
  have hFI (i : ℕ) (hi : i < n) : IntervalIntegrable (F i) volume (time i) (time (i+1)) := (hI i hi).add (hΔI i hi)
  have hFw (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun s => (Real.exp (-markedResponseReferenceExponent g s):ℂ)*F i s)
        volume (time i) (time (i+1)) := by
    have hW : ContinuousOn (fun s => (Real.exp (-markedResponseReferenceExponent g s):ℂ))
        (Icc (time i) (time (i+1))) := by
      apply Complex.continuous_ofReal.comp_continuousOn
      apply Real.continuous_exp.comp_continuousOn
      unfold markedResponseReferenceExponent
      exact (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
        (fun s hs => (hDen' i hi s hs).ne'))).neg
    exact (hFI i hi).continuousOn_mul (by simpa only [uIcc_of_le (hMon (Nat.le_succ i))] using hW)
  have hFd (i : ℕ) (hi : i < n) (s : ℝ) (hs : s ∈ Ioo (time i) (time (i+1))) :
      HasDerivAt (j i) ((2*heatContractionConstant*(g^2/(1-rgCoefficient*g^2*s)):ℝ)*j i s+F i s) s := by
    apply (hjd i hi s hs).congr_deriv
    dsimp only [F,Δ,c,b₀,Pi.add_apply]
    push_cast
    ring
  have h := marked_response_reference_le n hMon hZero hκ hMargin (j := j) (E := F) hj hFd hFI hFw
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hκ.le _))
  have hEach (i : ℕ) (hi : i < n) : (∫ s in (time i)..(time (i+1)),‖F i s‖) ≤
      (∫ s in (time i)..(time (i+1)),‖E i s‖)+(c*D*J)*(time (i+1)-time i) := by
    have hp : IntervalIntegrable (fun s => ‖E i s‖+c*D*J) volume (time i) (time (i+1)) :=
      (hI i hi).norm.add intervalIntegrable_const
    have h₀ := intervalIntegral.integral_mono_on (hMon (Nat.le_succ i)) (hFI i hi).norm hp
      (fun s hs => show ‖F i s‖ ≤ ‖E i s‖+c*D*J from (norm_add_le _ _).trans (add_le_add_left (by
        unfold Δ
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCov i hi s hs) hc) (hBound i hi s hs)
          (norm_nonneg _) (mul_nonneg hc hD)) _))
    rwa [intervalIntegral.integral_add (hI i hi).norm intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul,mul_comm (time (i+1)-time i)] at h₀
  have hTel (k : ℕ) : (∑ i ∈ Finset.range k,(time (i+1)-time i)) = time k-time 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hBudget := Finset.sum_le_sum (fun i hi => hEach i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hTel,hZero,sub_zero] at hBudget
  dsimp only [c] at hBudget
  linarith only [hBudget]

end FixedMass
