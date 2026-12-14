import FixedMass.RareRoughKernelWeightLimit
import FixedMass.PhysicalHeatFirstDifferenceKernel

/-! The selected observation points stay in one expanding chart, and
the true smoothed ordinary kernel converges at these moving points. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem rareRoughCellProjection_lift {r : ℝ} (hr : 0 < r) (o x : UnitTorus) :
    rareRoughCellProjection r o (rareCandidateLift r (x-o)) = x := by
  rw [rareRoughCellProjection,rareCandidateLift,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,
    torusProjection4_rareCenteredRepresentative,add_comm,sub_add_cancel]

theorem norm_rareCandidateLift_sub_eq {r : ℝ} (hr : 0 < r) (x o : UnitTorus) :
    ‖rareCandidateLift r (x-o)‖ = dist x o/r := by
  rw [rareCandidateLift,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_mul_inv,mul_comm]
  congr 1
  rw [← rareCenteredProjection_dist_zero 1 (rareCenteredRepresentative_mem 1 (x-o)),
    torusProjection4_rareCenteredRepresentative]
  simpa only [sub_self] using dist_sub_right x o o

theorem exists_rareOrdinaryPoint_lift_subsequence (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (o x y : ℕ → UnitTorus) {C D : ℝ}
    (hAnchor : ∀ᶠ n in atTop, dist (x n) (o n) ≤ C*r n ∧ dist (x n) (y n)/r n ≤ D) :
    ∃ (θ : ℕ → ℕ) (u v : Coordinates 4), StrictMono θ ∧
      ‖u‖ ≤ C ∧ ‖v‖ ≤ C+D ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (x (θ n)-o (θ n))) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (y (θ n)-o (θ n))) atTop (𝓝 v) := by
  let Z (n : ℕ) := (rareCandidateLift (r n) (x n-o n),rareCandidateLift (r n) (y n-o n))
  let K := Metric.closedBall (0 : Coordinates 4) C ×ˢ Metric.closedBall (0 : Coordinates 4) (C+D)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hZ : ∀ᶠ n in atTop, Z n ∈ K := by
    filter_upwards [hAnchor] with n hn
    change dist (rareCandidateLift (r n) (x n-o n)) 0 ≤ C ∧
      dist (rareCandidateLift (r n) (y n-o n)) 0 ≤ C+D
    simp only [dist_zero_right,norm_rareCandidateLift_sub_eq (hr n)]
    refine ⟨(div_le_iff₀ (hr n)).mpr hn.1,?_⟩
    have h := div_le_div_of_nonneg_right (dist_triangle (y n) (x n) (o n)) (hr n).le
    rw [add_div,dist_comm (y n) (x n)] at h
    linarith only [h,hn.2,(div_le_iff₀ (hr n)).mpr hn.1]
  obtain ⟨w,hw,θ,hθ,hLim⟩ := hK.tendsto_subseq' hZ.frequently
  have hw' : ‖w.1‖ ≤ C ∧ ‖w.2‖ ≤ C+D := by
    simpa only [K,mem_prod,Metric.mem_closedBall,dist_zero_right] using hw
  exact ⟨θ,w.1,w.2,hθ,hw'.1,hw'.2,(continuous_fst.tendsto w).comp hLim,
    (continuous_snd.tendsto w).comp hLim⟩

set_option maxHeartbeats 1500000 in
theorem tendsto_physicalRoughKernelEnvelope_moving_of_scaledKernel
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (ω n)))
    (o : ℕ → UnitTorus) (u v : ℕ → Coordinates 4) (x y : Coordinates 4)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y)) (A : ℂ) :
    let X (n : ℕ) := rareRoughCellProjection (r n) (o n)
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U n).operator (ω n))
    Tendsto (fun n ↦ ((r n)^6 : ℝ) • physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y)) atTop (𝓝 A) →
    Tendsto (fun n ↦ physicalRoughKernelEnvelope (ht n) (r n) (V n) (X n (u n)) (X n (v n)))
      atTop (𝓝 ((1+dist x y)^16*‖A‖)) := by
  intro X ht V hFixed
  obtain ⟨B,hB,hMod⟩ := exists_physicalHeatKernel_spatial_modulus_of_gap hm hδ hα
  have hT : Tendsto (fun n ↦ dist (u n) x+dist (v n) y) atTop (𝓝 0) := by
    simpa only [dist_self,add_zero] using
      (hx.dist (tendsto_const_nhds (x := x))).add (hy.dist (tendsto_const_nhds (x := y)))
  have hX := (hx.dist (tendsto_const_nhds (x := x))).eventually (Iio_mem_nhds (by norm_num : dist x x < 1))
  have hY := (hy.dist (tendsto_const_nhds (x := y))).eventually (Iio_mem_nhds (by norm_num : dist y y < 1))
  have hSmall : ∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n := by
    have hπ := hr₀.const_mul (2*Real.pi)
    have hαr := ((hr₀.pow 2).const_mul α).const_mul 4
    have hG := hr₀.const_mul (2*Real.sqrt (2*α))
    simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hπ hαr hG
    filter_upwards [hr₀.eventually (Iio_mem_nhds zero_lt_one),hπ.eventually (Iio_mem_nhds zero_lt_one),
      hαr.eventually (Iio_mem_nhds zero_lt_one),hG.eventually (Iio_mem_nhds zero_lt_one)] with n h₁ hπ hαn hG
    exact ⟨h₁.le,hπ.le,hαn.le,(le_div_iff₀ (hr n)).mpr hG.le⟩
  let Q (n : ℕ) (a b : Coordinates 4) := ((r n)^6 : ℝ) •
    physicalHeatSmoothedKernel (ht n) (V n) (X n a,X n b)
  have hQ : Tendsto (fun n ↦ Q n (u n) (v n)) atTop (𝓝 A) := by
    refine hFixed.congr_dist (squeeze_zero' (g := fun n ↦ B*(dist (u n) x+dist (v n) y))
      (.of_forall fun _ ↦ dist_nonneg) ?_ ?_)
    · filter_upwards [hX,hY,hSmall,hGap] with n hx' hy' hs hn
      have hDx := dist_rareRoughCellProjection_le (hr n).le (o n) x (u n)
      have hDy := dist_rareRoughCellProjection_le (hr n).le (o n) y (v n)
      rw [dist_comm x (u n)] at hDx
      rw [dist_comm y (v n)] at hDy
      have hXr := hDx.trans (mul_le_of_le_one_right (hr n).le hx'.le)
      have hYr := hDy.trans (mul_le_of_le_one_right (hr n).le hy'.le)
      have h := hMod (hr n) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (U n) (ω n) hn
        (X n x) (X n y) (X n (u n)) (X n (v n)) hXr hYr
      have hxNorm := (div_le_iff₀ (hr n)).2 (hDx.trans_eq (mul_comm _ _))
      have hyNorm := (div_le_iff₀ (hr n)).2 (hDy.trans_eq (mul_comm _ _))
      dsimp only [Q]
      rw [dist_comm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hxNorm hyNorm) hB)
    · simpa only [mul_zero] using hT.const_mul B
  have hD : Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 (dist x y)) := hx.dist hy
  have hTiny : ∀ᶠ n in atTop, r n*dist (u n) (v n) < 1/2 := by
    have h := hr₀.mul hD
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num))
  refine ((((tendsto_const_nhds (x := (1:ℝ))).add hD).pow 16).mul hQ.norm).congr' ?_
  filter_upwards [hTiny] with n hn
  dsimp only [Q,physicalRoughKernelEnvelope]
  rw [dist_rareRoughCellProjection_eq (hr n).le _ _ _ hn,mul_div_cancel_left₀ _ (hr n).ne',
    norm_smul,Real.norm_of_nonneg (by positivity)]
  ac_rfl

theorem rareOrdinary_threshold_le_kernel_limit {z : ℝ} (zₙ eₙ K : ℕ → ℝ) {v : ℝ}
    (hz : Tendsto zₙ atTop (𝓝 z)) (he : Tendsto eₙ atTop (𝓝 0)) (hK : Tendsto K atTop (𝓝 v))
    (hHit : ∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤ K n) : z ≤ v := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hz
  rw [sub_zero,one_mul] at h
  exact le_of_tendsto_of_tendsto h hK hHit

theorem rareOrdinary_positiveThreshold_contradiction
    {z c v C h : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hProfile : h ≤ Real.sqrt (2*(c*z^2)*v))
    (hObs : z ≤ C*h) (hBudget : C*Real.sqrt (2*c*v) < 1) : False := by
  have hSqrt : Real.sqrt (2*(c*z^2)*v) = Real.sqrt (2*c*v)*z := by
    rw [show 2*(c*z^2)*v = (2*c*v)*z^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hz.le]
  rw [hSqrt] at hProfile
  have h := hObs.trans (mul_le_mul_of_nonneg_left hProfile hC)
  rw [← mul_assoc] at h
  have h' := mul_lt_mul_of_pos_right hBudget hz
  linarith only [h,h']

end FixedMass
