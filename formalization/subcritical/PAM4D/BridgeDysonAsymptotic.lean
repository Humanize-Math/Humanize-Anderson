import PAM4D.BridgeDysonWinding
import PAM4D.Volume

/-! Interior comparison at the increasing period in the whole-space argument. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

/-- Deterministic potential assumptions on the event used for interior comparison. -/
structure BridgeBoxEnvelope (L A : ℝ) (U : PAMTorus L → ℂ) (V : Space4 → ℂ) : Prop where
  measurable_periodic : Measurable U
  measurable_euclidean : Measurable V
  periodic_bound : ∀ z, ‖U z‖ ≤ A * L
  euclidean_bound : ∀ z, ‖V z‖ ≤ A * L
  agree : ∀ z, ‖z‖ < L / 8 → U (torusProjection4 L z) = V z

private theorem euclideanHeat4_uniform_positive_time {τ t : ℝ} (hτ : 0 < τ) (htt : τ ≤ t) (z : Space4) :
    euclideanHeat4 t z ≤ ((4 * Real.pi * τ) ^ 2)⁻¹ := by
  have ht := hτ.trans_le htt
  unfold euclideanHeat4
  have hExp : Real.exp (-squareSum z / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg z)) (by positivity))
  calc
    _ ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by simpa using mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ ((4 * Real.pi * t) ^ 2)⁻¹)
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left htt (by positivity)) 2)

theorem bridgeDysonKernel_expanding_box_error {A τ T : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U : PAMTorus L → ℂ) (V : Space4 → ℂ), BridgeBoxEnvelope L A U V →
        ∀ t ∈ Icc τ T, ∀ x y : Space4, ‖x‖ ≤ L / 16 → ‖y‖ ≤ L / 16 →
          ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) t x y -
            bridgeDysonKernel volume euclideanHeatTransition V t x y‖ ≤ C * Real.exp (-c * L ^ 2) := by
  obtain ⟨K, hK, hBound⟩ := bridgeDysonKernel_winding_box_gaussian_error
  let c := (512 * T)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let H := ((4 * Real.pi * τ) ^ 2)⁻¹
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let j := K / τ ^ 2
  have hj : 0 ≤ j := by dsimp [j]; positivity
  let b := H * (8 * A * T)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let C := 1 + j + b
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c / 2, hC, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * Real.sqrt T),
    eventual_absorb_linear_in_power (a := A * T + 1) hc (show (1 : ℝ) < 2 by norm_num)] with L hL₁ hL₂ hAbsorb
  intro U V hUV t ht x y hx hy
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  letI : Fact (0 < L) := ⟨hL⟩
  have ht₀ := hτ.trans_le ht.1
  let r := L / 16
  let R := L / 16
  let M := A * L
  let D := 2 * M
  let E := Real.exp (-c * L ^ 2)
  have hM : 0 ≤ M := mul_nonneg hA hL.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hD' (z : Space4) : ‖U (torusProjection4 L z) - V z‖ ≤ D := by
    calc
      _ ≤ ‖U (torusProjection4 L z)‖ + ‖V z‖ := norm_sub_le _ _
      _ ≤ _ := by dsimp [D, M]; linarith [hUV.periodic_bound (torusProjection4 L z), hUV.euclidean_bound z]
  have hEq : ∀ z, ‖z‖ < r + R → U (torusProjection4 L z) = V z := by
    intro z hz
    apply hUV.agree z
    simpa only [r, R, show L / 16 + L / 16 = L / 8 by ring] using hz
  have hxy : ‖x - y‖ ≤ L / 2 := (norm_sub_le _ _).trans (by linarith)
  have hTL : 2 * Real.sqrt t ≤ L :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by norm_num)).trans hL₂
  have hCompare := hBound U V hUV.measurable_periodic hUV.measurable_euclidean hM hD hR
    hUV.periodic_bound hUV.euclidean_bound hD' hEq ht₀ hTL x y hx hy hxy
  have h1 : c ≤ (32 * t)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.2, ht₀])
  have h2 : c ≤ (512 * t)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.2])
  have hWind : Real.exp (-(L ^ 2) / (32 * t)) ≤ E := by
    apply Real.exp_le_exp.mpr
    change -(L ^ 2) / (32 * t) ≤ -c * L ^ 2
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg L)]
  have hExit : Real.exp (-(R ^ 2) / (2 * t)) ≤ E := by
    apply Real.exp_le_exp.mpr
    change -(R ^ 2) / (2 * t) ≤ -c * L ^ 2
    have hRearrange : -(R ^ 2) / (2 * t) = -((512 * t)⁻¹) * L ^ 2 := by
      dsimp [R]
      field_simp [ht₀.ne']
      ring
    rw [hRearrange]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg L)]
  have hWind' : K * Real.exp (-(L ^ 2) / (32 * t)) / t ^ 2 ≤ j * E := by
    calc
      _ ≤ K * Real.exp (-(L ^ 2) / (32 * t)) / τ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hτ.le ht.1 2)
      _ = j * Real.exp (-(L ^ 2) / (32 * t)) := by dsimp [j]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWind hj
  have hExit' : euclideanHeat4 t (x - y) * (D * (4 * Real.exp (-(R ^ 2) / (2 * t))) * t) ≤ b * L * E := by
    have he := euclideanHeat4_uniform_positive_time hτ ht.1 (x - y)
    have hDt : D * 4 * t ≤ 8 * A * T * L := by
      calc
        _ ≤ D * 4 * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = _ := by dsimp [D, M]; ring
    calc
      _ = euclideanHeat4 t (x - y) * (D * 4 * t) * Real.exp (-(R ^ 2) / (2 * t)) := by ring
      _ ≤ H * (8 * A * T * L) * E := by
        apply mul_le_mul _ hExit (Real.exp_nonneg _) (by positivity)
        exact mul_le_mul he hDt (by positivity) hH
      _ = _ := by dsimp [b]; ring
  have hCost : Real.exp (M * t) ≤ Real.exp (A * T * L) := Real.exp_le_exp.mpr (by
    rw [show A * T * L = M * T by dsimp [M]; ring]
    exact mul_le_mul_of_nonneg_left ht.2 hM)
  have hCoeff : j + b * L ≤ C * L := by
    have h := le_mul_of_one_le_right hj hL₁
    dsimp [C]
    nlinarith only [h, hL]
  have hPoly : L ≤ Real.exp L := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L)
  calc
    _ ≤ _ := hCompare
    _ ≤ ((j + b * L) * E) * Real.exp (A * T * L) := by
      apply mul_le_mul _ hCost (Real.exp_nonneg _) (by positivity)
      rw [add_mul]
      exact add_le_add hWind' hExit'
    _ ≤ (C * Real.exp L * E) * Real.exp (A * T * L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right (hCoeff.trans (mul_le_mul_of_nonneg_left hPoly hC.le)) (Real.exp_nonneg _)
    _ = C * Real.exp ((A * T + 1) * L - c * L ^ 2) := by
      dsimp [E]
      rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_two, neg_mul] using hAbsorb) hC.le

/-- The period in the growing-volume model, `ε⁻²`. -/
def bridgeGrowingPeriod (ε : ℝ) : ℝ := (ε⁻¹) ^ 2

theorem bridgeGrowingPeriod_tendsto : Tendsto bridgeGrowingPeriod (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [bridgeGrowingPeriod, Function.comp_apply, Real.rpow_two] using
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem bridgeGrowingPeriod_pos {ε : ℝ} (hε : 0 < ε) : 0 < bridgeGrowingPeriod ε :=
  sq_pos_of_pos (inv_pos.mpr hε)

private theorem bridgeGrowingPeriod_sq {ε : ℝ} (hε : 0 < ε) : (bridgeGrowingPeriod ε) ^ 2 = ε ^ (-(4 : ℝ)) := by
  rw [bridgeGrowingPeriod, ← pow_mul, Real.rpow_neg hε.le, inv_pow]
  exact congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast ε 4).symm

/-- The interior error has Gaussian cutoff-scale decay throughout the
expanding inner cube and a fixed positive compact time interval. -/
theorem bridgeDysonKernel_growing_period_error {A τ T : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), BridgeBoxEnvelope (bridgeGrowingPeriod ε) A U V →
        ∀ t ∈ Icc τ T, ∀ x y : Space4, ‖x‖ ≤ bridgeGrowingPeriod ε / 16 → ‖y‖ ≤ bridgeGrowingPeriod ε / 16 →
          ‖bridgeDysonKernel (periodMeasure4 (bridgeGrowingPeriod ε)) (periodicHeatTransition (bridgeGrowingPeriod ε))
            (U ∘ torusProjection4 (bridgeGrowingPeriod ε)) t x y -
            bridgeDysonKernel volume euclideanHeatTransition V t x y‖ ≤ C * Real.exp (-c * ε ^ (-(4 : ℝ))) := by
  obtain ⟨C, c, hC, hc, hError⟩ := bridgeDysonKernel_expanding_box_error hA hτ hT
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [bridgeGrowingPeriod_tendsto.eventually hError, self_mem_nhdsWithin] with ε hBound hε
  intro U V hUV t ht x y hx hy
  simpa only [bridgeGrowingPeriod_sq hε] using hBound U V hUV t ht x y hx hy

/-- The weak-coupling normalization preserves uniform interior convergence
on every fixed endpoint box and fixed positive compact time interval. -/
theorem bridgeDysonKernel_growing_period_normalized_small {A τ T : ℝ}
    (hA : 0 ≤ A) (hτ : 0 < τ) (hT : 0 < T) (coupling r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), BridgeBoxEnvelope (bridgeGrowingPeriod ε) A U V →
        ∀ t ∈ Icc τ T, ∀ x y : Space4, ‖x‖ ≤ r → ‖y‖ ≤ r →
          (Real.sqrt |Real.log ε| / |coupling|) *
          ‖bridgeDysonKernel (periodMeasure4 (bridgeGrowingPeriod ε)) (periodicHeatTransition (bridgeGrowingPeriod ε))
            (U ∘ torusProjection4 (bridgeGrowingPeriod ε)) t x y -
            bridgeDysonKernel volume euclideanHeatTransition V t x y‖ < δ := by
  obtain ⟨C, c, _, hc, hError⟩ := bridgeDysonKernel_growing_period_error hA hτ hT
  have hNorm : Tendsto (fun ε : ℝ => (Real.sqrt |Real.log ε| / |coupling|) *
      (C * Real.exp (-c * ε ^ (-(4 : ℝ))))) (𝓝[>] 0) (𝓝 0) := by
    convert (tendsto_sqrt_abs_log_mul_exp_inv_power hc (show (0 : ℝ) < 4 by norm_num)).const_mul
      (C / |coupling|) using 1
    · ext ε
      ring
    · simp
  have hSmall := (tendsto_order.1 hNorm).2 δ hδ
  filter_upwards [hError, hSmall, bridgeGrowingPeriod_tendsto.eventually_ge_atTop (16 * r)]
    with ε hBound hε hPeriod
  intro U V hUV t ht x y hx hy
  have hr : r ≤ bridgeGrowingPeriod ε / 16 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by linarith)
  exact (mul_le_mul_of_nonneg_left (hBound U V hUV t ht x y (hx.trans hr) (hy.trans hr))
    (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans_lt hε

/-- A real potential clipped to `[-M,M]`, viewed as a complex potential for
the Dyson construction. -/
def bridgeClippedPotential (M : ℝ) (V : Space4 → ℝ) (z : Space4) : ℂ :=
  (max (-M) (min M (V z)) : ℝ)

/-- The article's linear whole-space envelope gives bounded local input after
clipping at the deterministic upper bound on the larger cube. -/
theorem bridgeBoxEnvelope_of_clipped {L A κ : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (U : PAMTorus L → ℝ) (V : Space4 → ℝ) (hUm : Measurable U) (hVm : Measurable V)
    (hU : ∀ z, |U z| ≤ A * L) (hV : ∀ z, |V z| ≤ A * (L + κ * ‖z‖))
    (hAgree : ∀ z, ‖z‖ < L / 8 → U (torusProjection4 L z) = V z) :
    BridgeBoxEnvelope L (A * (1 + κ / 8)) (fun z => (U z : ℂ))
      (bridgeClippedPotential (A * (1 + κ / 8) * L) V) := by
  let M := A * (1 + κ / 8) * L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨Complex.continuous_ofReal.measurable.comp hUm, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.measurable.comp (measurable_const.max (measurable_const.min hVm))
  · intro z
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hU z).trans (by
      have hDiv : 0 ≤ κ / 8 := div_nonneg hκ (by norm_num)
      have h := mul_nonneg (mul_nonneg hA hDiv) hL.le
      nlinarith only [h])
  · intro z
    change ‖((max (-M) (min M (V z)) : ℝ) : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro z hz
    have hLocal : |V z| ≤ M := by
      calc
        _ ≤ A * (L + κ * ‖z‖) := hV z
        _ ≤ A * (L + κ * (L / 8)) := mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left (le_of_lt hz) hκ) _) hA
        _ = _ := by dsimp [M]; ring
    have hI := abs_le.mp hLocal
    change (U (torusProjection4 L z) : ℂ) = ((max (-M) (min M (V z)) : ℝ) : ℂ)
    rw [min_eq_right hI.2, max_eq_right hI.1, hAgree z hz]

theorem bridgeClippedDysonKernel_growing_period_normalized_small {A κ τ T : ℝ}
    (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hT : 0 < T) (coupling r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℝ) (V : Space4 → ℝ),
        Measurable U → Measurable V → (∀ z, |U z| ≤ A * bridgeGrowingPeriod ε) →
        (∀ z, |V z| ≤ A * (bridgeGrowingPeriod ε + κ * ‖z‖)) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
        ∀ t ∈ Icc τ T, ∀ x y : Space4, ‖x‖ ≤ r → ‖y‖ ≤ r →
          (Real.sqrt |Real.log ε| / |coupling|) *
          ‖bridgeDysonKernel (periodMeasure4 (bridgeGrowingPeriod ε)) (periodicHeatTransition (bridgeGrowingPeriod ε))
            (fun z => (U (torusProjection4 (bridgeGrowingPeriod ε) z) : ℂ)) t x y -
          bridgeDysonKernel volume euclideanHeatTransition
            (bridgeClippedPotential (A * (1 + κ / 8) * bridgeGrowingPeriod ε) V) t x y‖ < δ := by
  have hA' : 0 ≤ A * (1 + κ / 8) := by positivity
  filter_upwards [bridgeDysonKernel_growing_period_normalized_small hA' hτ hT coupling r hδ,
    self_mem_nhdsWithin] with ε hBound hε
  intro U V hUm hVm hU hV hEq t ht x y hx hy
  exact hBound _ _ (bridgeBoxEnvelope_of_clipped (bridgeGrowingPeriod_pos hε) hA hκ U V hUm hVm hU hV hEq)
    t ht x y hx hy

end PAM4D
