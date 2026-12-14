import FixedMass.PhysicalMarkedResponseClock

/-! The reference integrating factor is the exponent `-1/4` in the
marked response law, with an explicit finite-path error bound. -/

open Filter Function MeasureTheory Set
open scoped BigOperators Interval FixedMass

noncomputable section
namespace FixedMass

def markedResponseReferenceExponent (g s : ℝ) : ℝ :=
  -(1/4)*Real.log (1-rgCoefficient*g^2*s)

theorem markedResponseReferenceExponent_hasDerivAt {g s : ℝ}
    (hs : 0 < 1-rgCoefficient*g^2*s) :
    HasDerivAt (markedResponseReferenceExponent g)
      (2*heatContractionConstant*(g^2/(1-rgCoefficient*g^2*s))) s := by
  have hD : HasDerivAt (fun t : ℝ => 1-rgCoefficient*g^2*t) (-(rgCoefficient*g^2)) s := by
    simpa only [id_eq,mul_one,zero_sub] using
      (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).const_mul (rgCoefficient*g^2))
  apply ((hD.log hs.ne').const_mul (-(1/4:ℝ))).congr_deriv
  rw [rgCoefficient_eq_heatContraction]
  ring

theorem markedResponseReferenceExponent_exp {g s : ℝ} (h : 0 < 1-rgCoefficient*g^2*s) :
    Real.exp (markedResponseReferenceExponent g s) = (1-rgCoefficient*g^2*s)^(-(1/4:ℝ)) := by
  rw [Real.rpow_def_of_pos h]
  congr 1
  unfold markedResponseReferenceExponent
  ring

set_option maxHeartbeats 1300000 in
theorem marked_response_reference_le (n : ℕ) {time : ℕ → ℝ} (hMon : Monotone time) (hZero : time 0 = 0)
    {g κ : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*time n)
    {j E : ℕ → ℝ → ℂ}
    (hj : ∀ i < n, ContinuousOn (j i) (Icc (time i) (time (i+1))))
    (hjd : ∀ i < n, ∀ s ∈ Ioo (time i) (time (i+1)), HasDerivAt (j i)
      ((2*heatContractionConstant*(g^2/(1-rgCoefficient*g^2*s)) : ℝ)*j i s+E i s) s)
    (hI : ∀ i < n, IntervalIntegrable (E i) volume (time i) (time (i+1)))
    (hIw : ∀ i < n, IntervalIntegrable (fun s => (Real.exp (-markedResponseReferenceExponent g s):ℂ)*E i s)
      volume (time i) (time (i+1))) :
    ‖j n (time n)-((1-rgCoefficient*g^2*time n)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+(∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖) := by
  have hd : 0 ≤ rgCoefficient*g^2 := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (mul_nonneg (by norm_num) heatContractionConstant_pos.le) (sq_nonneg _)
  have hDen (s : ℝ) (hs : s ≤ time n) : κ ≤ 1-rgCoefficient*g^2*s :=
    hMargin.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hd) _)
  let A := markedResponseReferenceExponent g
  have hA₀ : A 0 = 0 := by simp [A,markedResponseReferenceExponent]
  have hA : ContinuousOn A (Icc 0 (time n)) := fun s hs =>
    (markedResponseReferenceExponent_hasDerivAt (hκ.trans_le (hDen s hs.2))).continuousAt.continuousWithinAt
  have hA₁ (s : ℝ) (hs : s ∈ Icc 0 (time n)) : 0 ≤ A s := by
    apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    exact Real.log_nonpos (hκ.trans_le (hDen s hs.2)).le (sub_le_self _ (mul_nonneg hd hs.1))
  have hAB : A (time n) ≤ -(1/4)*Real.log κ :=
    mul_le_mul_of_nonpos_left (Real.log_le_log hκ hMargin) (by norm_num)
  have hAd (i : ℕ) (hi : i < n) (s : ℝ) (hs : s ∈ Ioo (time i) (time (i+1))) :
      HasDerivAt A (2*heatContractionConstant*(g^2/(1-rgCoefficient*g^2*s))) s :=
    markedResponseReferenceExponent_hasDerivAt (hκ.trans_le (hDen s (hs.2.le.trans (hMon (Nat.succ_le_of_lt hi)))))
  have h := marked_response_integrating_factor_le n hMon hZero hA₀ hA hA₁ hAB hAd hj hjd hI hIw
  have hE : Real.exp (A (time n))=(1-rgCoefficient*g^2*time n)^(-(1/4:ℝ)) :=
    markedResponseReferenceExponent_exp (hκ.trans_le hMargin)
  have hκPow : Real.exp (-(1/4:ℝ)*Real.log κ) = κ^(-(1/4:ℝ)) := by
    rw [Real.rpow_def_of_pos hκ]
    congr 1 <;> ring
  rwa [hE,hκPow] at h

end FixedMass
