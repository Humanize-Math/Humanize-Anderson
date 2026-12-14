import FixedMass.RareExpandingHeatProfile
import PAM4D.L2ProductMarginal

/-! Quadratic-norm convergence of the normalized, centered heat vectors. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem tendsto_rareExpandingHeatProfile_L2 {L s : ℕ → ℝ} {a : ℝ}
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 a)) (ha : 0 < a) (x : Coordinates 4)
    (F : ℕ → EuclideanRealL2) (f : EuclideanRealL2)
    (hF : ∀ n, ⇑(F n) =ᵐ[volume] rareExpandingHeatProfile (L n) (s n) x)
    (hf : ⇑f =ᵐ[volume] fun y => euclideanHeat4 a (x-y)) :
    Tendsto F atTop (𝓝 f) := by
  obtain ⟨B,hB,hGauss⟩ := exists_rareExpandingHeatProfile_gaussian_bound ha x
  let c := 1/(128*a)
  let G (y : Coordinates 4) := B*gaussianProfile c y
  let H (n : ℕ) (y : Coordinates 4) := rareExpandingHeatProfile (L n) (s n) x y
  let u (y : Coordinates 4) := euclideanHeat4 a (x-y)
  let K (n : ℕ) (y : Coordinates 4) := (H n y-u y)^2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hK (n : ℕ) : AEStronglyMeasurable (K n) volume :=
    (((measurable_rareExpandingHeatProfile (L n) (s n) x).sub
      ((euclideanHeat4_measurable a).comp (measurable_const.sub measurable_id))).pow_const 2).aestronglyMeasurable
  have hKlim (y : Coordinates 4) : Tendsto (fun n => K n y) atTop (𝓝 0) := by
    simpa only [K,H,u,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((tendsto_rareExpandingHeatProfile hL hs ha x y).sub (tendsto_const_nhds (x := u y))).pow 2
  have hNH : ∀ᶠ n in atTop, ∀ y, H n y ≤ G y := by
    have hLo := hs.eventually (Ioi_mem_nhds (show a/2 < a by linarith only [ha]))
    have hHi := hs.eventually (Iio_mem_nhds (show a < 2*a by linarith only [ha]))
    filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ)),hLo,hHi] with n hn hnLo hnHi
    exact hGauss hn hnLo.le hnHi.le
  have hGu (y : Coordinates 4) : u y ≤ G y :=
    le_of_tendsto (tendsto_rareExpandingHeatProfile hL hs ha x y) (hNH.mono fun n hn => hn y)
  let bound (y : Coordinates 4) := (2*B)^2*gaussianProfile (2*c) y
  have hBoundInt : Integrable bound := (gaussianProfile_integrable (n := 4) (mul_pos (by norm_num) hc)).const_mul _
  have hEq (y : Coordinates 4) : (2*G y)^2 = bound y := by
    unfold G bound
    rw [← mul_assoc,mul_pow,gaussianProfile,← Real.exp_nat_mul,gaussianProfile]
    rw [show ((2:ℕ):ℝ)*(-c*squareSum y) = -(2*c)*squareSum y by push_cast; ring]
  have hBound : ∀ᶠ n in atTop, ∀ᵐ y ∂(volume : Measure (Coordinates 4)), ‖K n y‖ ≤ bound y := by
    filter_upwards [hNH] with n hn
    refine ae_of_all _ fun y => ?_
    have h : ‖H n y-u y‖ ≤ 2*G y := by
      calc
        _ ≤ ‖H n y‖+‖u y‖ := norm_sub_le _ _
        _ = H n y+u y := by
          rw [Real.norm_of_nonneg (rareExpandingHeatProfile_nonneg _ _ _ _),Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
        _ ≤ G y+G y := add_le_add (hn y) (hGu y)
        _ = _ := (two_mul _).symm
    change ‖(H n y-u y)^2‖ ≤ _
    rw [norm_pow,← hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hInt := tendsto_integral_filter_of_dominated_convergence bound (.of_forall hK)
    hBound hBoundInt (.of_forall hKlim)
  simp only [integral_zero] at hInt
  have hNorm (n : ℕ) : ‖F n-f‖^2 = ∫ y,K n y := by
    rw [realL2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F n) f,hF n,hf] with y hSub h₁ h₂
    simp only [hSub,Pi.sub_apply,h₁,h₂,K,H,u]
  have hStrong : Tendsto (fun n => ‖F n-f‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hInt
    rw [show Real.sqrt 0 = 0 by simp] at h
    apply h.congr'
    exact .of_forall fun n => by
      change Real.sqrt (∫ y,K n y) = ‖F n-f‖
      rw [← hNorm,Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 hStrong

end FixedMass
