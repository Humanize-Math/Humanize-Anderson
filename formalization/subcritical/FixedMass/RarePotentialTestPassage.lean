import FixedMass.RareCutoffPairingError
import FixedMass.RareWeakPotentialTestProduct
import FixedMass.RareGeometricRateLimits
import FixedMass.RareWeakHeatTest
import FixedMass.RareHeatLInf
import FixedMass.RareCutoffHeatProbe

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tendsto_rarePotential_test_pairing_of_weighted_approximation
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (hη₀ : Tendsto η atTop (𝓝 0))
    {Q q α β C Ctest Ctail a Cweighted : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hηQ : ∀ j, η j ≤ Q*q^j) (hα : 0 < α) (hα' : α < 1)
    (hβ : 0 < β) (hC : 0 ≤ C) (hCtest : 0 ≤ Ctest) (hCtail : 0 ≤ Ctail) (ha : 0 < a)
    (hCweighted : 0 ≤ Cweighted) (n : ℕ)
    (T : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (u h : EuclideanRealL2) (k : RareWeakPDETest)
    (χ : Coordinates 4 → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) {E : Set (Coordinates 4)} (hE : MeasurableSet E)
    (hPlateau : ∀ x ∈ E, χ x = 1) (hkPlateau : ∀ x, χ x*k.value x = k.value x)
    (hRate : ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β)
    (hTest : ∀ (j : ℕ), ‖T j k.asLp‖ ≤ Ctest*((j:ℝ)+1)^4)
    (hCutoffTail : ∀ j, ‖rareL2Cutoff hE.compl (T j k.asLp)‖ ≤
      Ctail*(η j)⁻¹^6*Real.exp (-(a/η j))) :
    let S (j : ℕ) := rareEuclideanHeatAtTime (α*(η j)^2)
    let H (j : ℕ) := rareEuclideanHeatAtTime ((1-α)*(η j)^2)
    let M := rareEuclideanCutoffMultiplication χ hχ.measurable hχ₀ hχ₁
    let v (j : ℕ) := M (rareEuclideanHeatAtTime (η j) u)
    let w (j : ℕ) (x : Coordinates 4) := χ x*rareEuclideanHeatFn (η j) u x
    (∀ (j : ℕ) A, 0 ≤ A → (∀ x, (1+‖x‖)^12*‖w j x‖ ≤ A) →
      ‖⟪T j k.asLp,v j⟫_ℝ - (∫ x,h x*(S j k.asLp x*S j (v j) x))‖ ≤
        Cweighted*(η j)^2*((j:ℝ)+1)^n*A) →
    Tendsto (fun j ↦ ⟪T j k.asLp,H j u⟫_ℝ) atTop (𝓝 (∫ x,h x*(k.value x*u x))) := by
  intro S H M v w hWeighted
  let G (j : ℕ) := rareEuclideanHeatAtTime (η j) u
  have hG (j : ℕ) : ‖G j‖ ≤ ‖u‖ :=
    (((rareEuclideanHeatAtTime (η j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le (η j)) (norm_nonneg _))).trans_eq (one_mul _)
  let A := C*((1-α)^β+1)
  have hA : 0 ≤ A := mul_nonneg hC (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hα'.le) _) zero_le_one)
  have hHeat (j : ℕ) : ‖H j u-G j‖ ≤ A*(η j)^β := by
    have hh := hRate ((1-α)*(η j)^2) (mul_pos (sub_pos.mpr hα') (sq_pos_of_pos (hη j)))
    have hh₀ := hRate (η j) (hη j)
    change ‖H j u-u‖ ≤ C*((1-α)*(η j)^2)^β at hh
    change ‖G j-u‖ ≤ C*(η j)^β at hh₀
    have hη₂ : ((η j)^2)^β ≤ (η j)^β :=
      Real.rpow_le_rpow (sq_nonneg _) (by nlinarith only [mul_nonneg (hη j).le (sub_nonneg.mpr (hη₁ j))]) hβ.le
    rw [Real.mul_rpow (sub_nonneg.mpr hα'.le) (sq_nonneg _)] at hh
    have hH := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη₂
      (Real.rpow_nonneg (sub_nonneg.mpr hα'.le) _)) hC)
    calc
      _ ≤ ‖H j u-u‖+‖G j-u‖ := by
        have h := norm_add_le (H j u-u) (u-G j)
        rw [sub_add_sub_cancel,norm_sub_rev u] at h
        exact h
      _ ≤ C*((1-α)^β*(η j)^β)+C*(η j)^β := add_le_add hH hh₀
      _ = _ := by dsimp only [A]; ring
  have hDiff₁ : Tendsto (fun j ↦ ⟪T j k.asLp,H j u⟫_ℝ - ⟪T j k.asLp,G j⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hLim := (tendsto_rare_geometric_polynomial_power η (fun n ↦ (hη n).le) hQ hq hq₁ hβ hηQ 4).const_mul
      (Ctest*A)
    rw [mul_zero] at hLim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hLim
    rw [← inner_sub_right]
    exact ((norm_inner_le_norm _ _).trans (mul_le_mul (hTest j) (hHeat j) (norm_nonneg _) (by positivity))).trans_eq
      (by ring)
  have hDiff₂ : Tendsto (fun j ↦ ⟪T j k.asLp,G j⟫_ℝ-⟪T j k.asLp,v j⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (tendsto_rare_small_radius_inverse_power_exp η hη hη₀ ha 6).const_mul (Ctail*‖u‖)
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hh
    refine (rare_cutoff_pairing_error_le hE hχ.measurable hχ₀ hχ₁ hPlateau (T j k.asLp) (G j)).trans ?_
    exact (mul_le_mul (hCutoffTail j) (hG j) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  obtain ⟨R,hR⟩ := hχc.isBounded.subset_closedBall (0:Coordinates 4)
  let R₀ := max 0 R
  let W := (1+R₀)^12*(‖u‖/(4*Real.pi))
  have hW : 0 ≤ W := by dsimp only [W,R₀]; positivity
  have hWBound (j : ℕ) (x : Coordinates 4) : (1+‖x‖)^12*‖w j x‖ ≤ W/(η j) := by
    by_cases hχx : χ x = 0
    · simp only [w,hχx,zero_mul,norm_zero,mul_zero]
      exact div_nonneg hW (hη j).le
    · have hRx : ‖x‖ ≤ R₀ :=
        ((dist_zero_right x) ▸ Metric.mem_closedBall.mp (hR (subset_tsupport _ hχx))).trans (le_max_right _ _)
      have hh := rareEuclideanHeatFn_norm_le_inverse_time (hη j) u x
      have hw : ‖w j x‖ ≤ ‖u‖/(4*Real.pi*η j) := by
        dsimp only [w]
        rw [norm_mul,Real.norm_of_nonneg (hχ₀ x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x)).trans hh
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left hRx _) 12) hw
        (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [W]
      ring
  let I (j : ℕ) := ∫ x,h x*(S j k.asLp x*S j (v j) x)
  have hDiff₃ : Tendsto (fun j ↦ ⟪T j k.asLp,v j⟫_ℝ-I j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (tendsto_rare_geometric_polynomial_power η (fun n ↦ (hη n).le) hQ hq hq₁ zero_lt_one
      hηQ n).const_mul (Cweighted*W)
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hh
    exact (hWeighted j (W/(η j)) (div_nonneg hW (hη j).le) (hWBound j)).trans_eq (by
      rw [Real.rpow_one]
      field_simp [(hη j).ne']
      ring)
  have hV : Tendsto v atTop (𝓝 (M u)) :=
    (M.continuous.tendsto u).comp ((tendsto_rareEuclideanHeatAtTime_zero u).comp hη₀)
  let t (j : ℕ) := α*(η j)^2
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hη₀.pow 2).const_mul α
  have hSV : Tendsto (fun j ↦ S j (v j)) atTop (𝓝 (M u)) :=
    tendsto_rareEuclideanHeatAtTime_apply_of_tendsto_zero ht hV
  let Gk (j : ℕ) := rareScaledHeatFn (t j) k.value
  obtain ⟨B,hB,hB'⟩ := exists_rareSmoothTest_uniform_heat_error k
  obtain ⟨B₀,hB₀⟩ := k.compact.exists_bound_of_continuousOn k.smooth.continuous.continuousOn
  let C₀ := max 0 B₀
  have hC₀ : 0 ≤ C₀ := le_max_left _ _
  have hkB (x : Coordinates 4) : ‖k.value x‖ ≤ C₀ := by
    by_cases h : k.value x = 0
    · rw [h,norm_zero]; exact hC₀
    · exact (hB₀ x (subset_tsupport _ h)).trans (le_max_right _ _)
  let e (j : ℕ) := B*Real.sqrt (t j)
  have he (j : ℕ) : 0 ≤ e j := mul_nonneg hB (Real.sqrt_nonneg _)
  have he₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).const_mul B
  have hProduct := tendsto_rare_weakPotential_test_product h (M u) Gk k.value
    (fun j ↦ rareScaledHeatFn_measurable (t j) k.smooth.continuous.measurable) k.smooth.continuous.measurable
    hC₀ hkB e he he₀ (fun j x ↦ hB' (t j) x) _ hSV
  have hS k' : ⇑(S k' k.asLp) =ᵐ[volume] Gk k' :=
    rareEuclideanHeatAtTime_coe_of_toLp (t k') k.value _
  have hProductI (j : ℕ) : (∫ x,h x*(Gk j x*S j (v j) x)) = I j :=
    integral_congr_ae ((hS j).mono fun x hx ↦
      congrArg (fun w : ℝ ↦ h x*(w*S j (v j) x)) hx.symm)
  have hProductU : (∫ x,h x*(k.value x*M u x)) = ∫ x,h x*(k.value x*u x) := by
    apply integral_congr_ae
    filter_upwards [rareEuclideanCutoffMultiplication_coe χ hχ.measurable hχ₀ hχ₁ u] with x hx
    rw [hx,← mul_assoc (k.value x), mul_comm (k.value x) (χ x),hkPlateau]
  have hI : Tendsto I atTop (𝓝 (∫ x,h x*(k.value x*u x))) := by
    rw [hProductU] at hProduct
    exact hProduct.congr hProductI
  have h := hDiff₁.add (hDiff₂.add (hDiff₃.add hI))
  simp only [zero_add] at h
  refine h.congr fun j ↦ ?_
  change (⟪T j k.asLp,H j u⟫_ℝ-⟪T j k.asLp,G j⟫_ℝ)+
    ((⟪T j k.asLp,G j⟫_ℝ-⟪T j k.asLp,v j⟫_ℝ)+((⟪T j k.asLp,v j⟫_ℝ-I j)+I j)) = _
  abel

end FixedMass
