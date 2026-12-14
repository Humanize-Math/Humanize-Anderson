import PAM4D.NoiseCells
import PAM4D.BridgeDysonAsymptotic

/-! Simultaneous high-probability bounds for the whole and growing torus fields. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private theorem gaussian_mul_coordinate_bracket4 (x : Coordinates 4) :
    Real.exp (-(‖x‖ ^ 2)) ≤ (16 : ℝ) ^ 4 * (1 + ∑ j : Fin 4, (x j) ^ 2) ^ (-(4 : ℝ)) := by
  let t := ‖x‖ ^ 2
  let v : ℝ := 1 + ∑ j : Fin 4, (x j) ^ 2
  have hv : 0 < v := by
    dsimp [v]
    positivity
  have hsum : (∑ j : Fin 4, (x j) ^ 2) ≤ 4 * t := by
    calc
      _ ≤ ∑ _j : Fin 4, t := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
      _ = _ := by simp
  have h : v ≤ 16 * Real.exp (t / 4) := by
    calc
      _ ≤ 16 * (1 + t / 4) := by dsimp [v]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (t / 4)) (by norm_num)
  have hpow : v ^ 4 ≤ (16 : ℝ) ^ 4 * Real.exp t := by
    refine (pow_le_pow_left₀ hv.le h 4).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  change Real.exp (-t) ≤ (16 : ℝ) ^ 4 * v ^ (-(4 : ℝ))
  rw [Real.exp_neg, Real.rpow_neg (le_of_lt hv), ← Nat.cast_ofNat (R := ℝ) (n := 4),
    Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hv 4)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hpow

theorem gaussian_lattice_norm_sq_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      (∑' k : Grid 4, ENNReal.ofReal (Real.exp (-(‖gridPoint d k‖ ^ 2)))) ≤ ENNReal.ofReal (C * (d ^ 4)⁻¹) := by
  obtain ⟨C, hC, hL⟩ := normalized_shifted_lattice (n := 4) (s := 8) (bound := 1) (by norm_num) (by norm_num)
  refine ⟨16 ^ 4 * C.toReal, by positivity, ?_⟩
  intro d hd hd'
  let f (k : Grid 4) := ENNReal.ofReal ((1 + ∑ j : Fin 4, (gridPoint d k j) ^ 2) ^ (-(4 : ℝ)))
  let a := ENNReal.ofReal (d ^ 4)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSum : a * (∑' k, f k) ≤ C := by
    simpa only [a, f, Pi.zero_apply, sub_zero, show -(8 : ℝ) / 2 = -4 by norm_num] using hL d hd hd' 0
  have hfin : (∑' k, f k) ≤ a⁻¹ * C := by
    rw [← ENNReal.inv_mul_cancel_left ha ha' (b := ∑' k, f k)]
    exact mul_le_mul_left' hSum _
  calc
    _ ≤ ∑' k : Grid 4, ENNReal.ofReal ((16 : ℝ) ^ 4) * f k := by
      apply ENNReal.tsum_le_tsum
      intro k
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (gaussian_mul_coordinate_bracket4 (gridPoint d k))
    _ = ENNReal.ofReal ((16 : ℝ) ^ 4) * ∑' k, f k := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((16 : ℝ) ^ 4) * (a⁻¹ * C) := mul_le_mul_left' hfin _
    _ = _ := by
      dsimp only [a]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < d ^ 4),
        ← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      ring

theorem noiseCell4_dist_anchor {ε : ℝ} (hε : 0 < ε) {x z : Coordinates 4}
    (hz : z ∈ noiseCell4 x ε) : ‖x‖ ≤ ‖z‖ + ε := by
  refine (norm_le_insert' x z).trans ?_
  apply add_le_add_left
  refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun j => ?_
  have hx := mem_pi.mp hz j (mem_univ j)
  change |x j - z j| ≤ ε
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hx.2]

private theorem growingNoiseCover_card {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (Fintype.card (Fin 4 → Fin ⌈bridgeGrowingPeriod ε / ε⌉₊) : ℝ≥0∞) ≤
      ENNReal.ofReal (16 * (ε ^ 12)⁻¹) := by
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hRatio : bridgeGrowingPeriod ε / ε = (ε⁻¹) ^ 3 := by
    rw [bridgeGrowingPeriod, div_eq_mul_inv]
    ring
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ bridgeGrowingPeriod ε / ε by
    exact div_nonneg (bridgeGrowingPeriod_pos hε).le hε.le)
  have hBound : (⌈bridgeGrowingPeriod ε / ε⌉₊ : ℝ) ≤ 2 * (ε⁻¹) ^ 3 := by
    rw [hRatio] at hCeil ⊢
    linarith [one_le_pow₀ hεinv (n := 3)]
  rw [← ENNReal.ofReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hBound 4).trans_eq ?_
  rw [mul_pow, ← pow_mul, inv_pow]
  norm_num

/-- Quantitative linear potential envelope with a remainder of order
ε² in probability. The hypotheses on the fields are their continuous
versions of the indicated white-noise tests and the local test scales.
The periodic bound is stated for the positive fundamental cell. -/
theorem whiteNoiseGrowingEnvelope_of_test_bounds
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {ρ : Measure E} {P : Measure Ω} (W : WhiteNoiseLaw ρ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [MeasurableSpace F] {η : Measure F} (V : WhiteNoiseLaw η P),
      ∀ {ε Λ S : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ -Real.log ε → 0 ≤ Λ → 0 < S →
      ∀ {coupling : ℝ}, |coupling| ≤ Λ →
      ∀ (testWhole : Coordinates 4 → Lp ℝ 2 ρ) (testPer : Coordinates 4 → Lp ℝ 2 η)
        (ξWhole ξPer : Coordinates 4 → Ω → ℝ),
        (∀ x, ξWhole x =ᵐ[P] W.evaluate (testWhole x)) → (∀ x, ξPer x =ᵐ[P] V.evaluate (testPer x)) →
        (∀ ω, Continuous (fun x => ξWhole x ω)) → (∀ ω, Continuous (fun x => ξPer x ω)) →
        (∀ x, ‖testWhole x‖ ≤ S / ε ^ 2) → (∀ x, ‖testPer x‖ ≤ S / ε ^ 2) →
        (∀ x y, dist x y < 3 * ε → ‖testWhole x - testWhole y‖ ≤ ((S / ε ^ 2) / (3 * ε)) * dist x y) →
        (∀ x y, dist x y < 3 * ε → ‖testPer x - testPer y‖ ≤ ((S / ε ^ 2) / (3 * ε)) * dist x y) →
        let g := coupling / Real.sqrt (-Real.log ε)
        P {ω | ¬ ((∀ x, |g * ξWhole x ω| ≤ 330 * Λ * S * (bridgeGrowingPeriod ε + ‖x‖)) ∧
              ∀ x ∈ periodCell (bridgeGrowingPeriod ε), |g * ξPer x ω| ≤ 330 * Λ * S * bridgeGrowingPeriod ε)} ≤
          ENNReal.ofReal (C * ε ^ 2) := by
  obtain ⟨D, hD, hDsum⟩ := gaussian_lattice_norm_sq_sum
  refine ⟨1026 * (D + 16), by positivity, ?_⟩
  intro F hF η V ε Λ S hε hε₁ hℓ hΛ hS coupling hcoup testWhole testPer ξWhole ξPer hξWhole hξPer hContWhole hContPer hNormWhole hNormPer hLipWhole hLipPer
  let L := bridgeGrowingPeriod ε
  let m := S / ε ^ 2
  let base := Real.sqrt (14 * (-Real.log ε))
  let a (k : Grid 4) := ‖gridPoint (ε ^ 3) k‖
  let J := Fin 4 → Fin ⌈L / ε⌉₊
  let g := coupling / Real.sqrt (-Real.log ε)
  let B (k : Grid 4) := {ω | ∃ x ∈ noiseCell4 (gridPoint ε k) ε, 66 * m * (base + a k) < |ξWhole x ω|}
  let A (k : J) := {ω | ∃ x ∈ noiseCell4 (fun i => ε * (k i : ℕ)) ε, 66 * m * base < |ξPer x ω|}
  have hbase : 1 ≤ base := by
    dsimp [base]
    exact (by norm_num : (1 : ℝ) = Real.sqrt 1) ▸ Real.sqrt_le_sqrt (by linarith)
  have hbaseSq : base ^ 2 = 14 * (-Real.log ε) := Real.sq_sqrt (by linarith)
  have hlog : 0 < -Real.log ε := by linarith
  have hbaseExp : Real.exp (-(base ^ 2)) = ε ^ 14 := by
    rw [hbaseSq, show -(14 * -Real.log ε) = (14 : ℕ) * Real.log ε by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hε]
  have hB (k : Grid 4) : P (B k) ≤ ENNReal.ofReal (1026 * ε ^ 14) * ENNReal.ofReal (Real.exp (-(a k ^ 2))) := by
    refine (W.noiseCell4_abs_gaussian_tail testWhole ξWhole hξWhole hContWhole hε (by positivity : 0 < m)
      (hbase.trans (le_add_of_nonneg_right (norm_nonneg _))) hNormWhole hLipWhole (gridPoint ε k)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← hbaseExp, mul_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ base by linarith) (show 0 ≤ a k from norm_nonneg _)]
  have hA (k : J) : P (A k) ≤ ENNReal.ofReal (1026 * ε ^ 14) := by
    rw [← hbaseExp]
    exact V.noiseCell4_abs_gaussian_tail testPer ξPer hξPer hContPer hε (by positivity : 0 < m)
      hbase hNormPer hLipPer _
  have hfold {d : ℝ} (hd : 0 ≤ d) :
      ENNReal.ofReal (1026 * ε ^ 14) * ENNReal.ofReal (d * (ε ^ 12)⁻¹) =
        ENNReal.ofReal (1026 * d * ε ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hε.ne']
    ring
  have hBsum : P (⋃ k, B k) ≤ ENNReal.ofReal (1026 * D * ε ^ 2) := by
    calc
      _ ≤ ∑' k, P (B k) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (1026 * ε ^ 14) * ENNReal.ofReal (Real.exp (-(a k ^ 2))) :=
        ENNReal.tsum_le_tsum hB
      _ = _ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1026 * ε ^ 14) * ENNReal.ofReal (D * (ε ^ 12)⁻¹) := by
        apply mul_le_mul_left'
        simpa only [a, ← pow_mul] using hDsum (d := ε ^ 3) (by positivity) (pow_le_one₀ hε.le hε₁)
      _ = _ := hfold hD
  have hAsum : P (⋃ k, A k) ≤ ENNReal.ofReal (1026 * 16 * ε ^ 2) := by
    calc
      _ ≤ ∑' k, P (A k) := measure_iUnion_le _
      _ ≤ ∑' _ : J, ENNReal.ofReal (1026 * ε ^ 14) := ENNReal.tsum_le_tsum hA
      _ = ENNReal.ofReal (1026 * ε ^ 14) * (Fintype.card J : ℝ≥0∞) := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
      _ ≤ ENNReal.ofReal (1026 * ε ^ 14) * ENNReal.ofReal (16 * (ε ^ 12)⁻¹) :=
        mul_le_mul_left' (growingNoiseCover_card hε hε₁) _
      _ = _ := hfold (by norm_num)
  have hRoot : 1 ≤ Real.sqrt (-Real.log ε) := by
    simpa using Real.sqrt_le_sqrt hℓ
  have hBaseRoot : base = Real.sqrt 14 * Real.sqrt (-Real.log ε) := Real.sqrt_mul (by norm_num) _
  have hBound {b v : ℝ} (hb : 0 ≤ b) (hv : |v| ≤ 66 * m * (base + b)) :
      |g * v| ≤ 264 * Λ * m + 66 * Λ * m * b := by
    let s := Real.sqrt (-Real.log ε)
    have hs : 0 < s := Real.sqrt_pos.mpr hlog
    have hFour : Real.sqrt (14 : ℝ) ≤ 4 := (Real.sqrt_le_iff.mpr (by norm_num))
    have hs' : 1 ≤ s := hRoot
    have hAux : (base + b) / s ≤ 4 + b := by
      apply (div_le_iff₀ hs).mpr
      rw [hBaseRoot]
      nlinarith [mul_le_mul_of_nonneg_right hFour hs.le, mul_nonneg hb (sub_nonneg.mpr hs')]
    calc
      _ = (|coupling| / s) * |v| := by rw [abs_mul, abs_div, abs_of_nonneg hs.le]
      _ ≤ (Λ / s) * (66 * m * (base + b)) :=
        mul_le_mul (div_le_div_of_nonneg_right hcoup hs.le) hv (abs_nonneg _) (by positivity)
      _ = (66 * Λ * m) * ((base + b) / s) := by ring
      _ ≤ (66 * Λ * m) * (4 + b) := mul_le_mul_of_nonneg_left hAux (by positivity)
      _ = _ := by ring
  have hm : m = S * L := by simp [m, L, bridgeGrowingPeriod, inv_pow, div_eq_mul_inv]
  have hL₁ : 1 ≤ L := by
    exact one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  have hSub : {ω | ¬ ((∀ x, |g * ξWhole x ω| ≤ 330 * Λ * S * (L + ‖x‖)) ∧
      ∀ x ∈ periodCell L, |g * ξPer x ω| ≤ 330 * Λ * S * L)} ⊆ (⋃ k, B k) ∪ ⋃ k, A k := by
    intro ω hω
    apply Classical.byContradiction
    intro hOff
    apply hω
    constructor
    · intro x
      obtain ⟨k, hk⟩ := exists_mem_noiseCell4 hε x
      have hField : |ξWhole x ω| ≤ 66 * m * (base + a k) := le_of_not_gt fun h =>
        hOff (Or.inl (mem_iUnion.mpr ⟨k, x, hk, h⟩))
      have hAeq : a k = ε ^ 2 * ‖gridPoint ε k‖ := by
        have he : gridPoint (ε ^ 3) k = ε ^ 2 • gridPoint ε k := by
          ext i
          simp only [gridPoint, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only [a]
        rw [he, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hεL : L * ε ^ 2 = 1 := by dsimp [L, bridgeGrowingPeriod]; field_simp [hε.ne']
      have hScale : 66 * Λ * m * a k = 66 * Λ * S * ‖gridPoint ε k‖ := by
        rw [hm, hAeq]
        calc
          _ = 66 * Λ * S * ‖gridPoint ε k‖ * (L * ε ^ 2) := by ring
          _ = _ := by rw [hεL, mul_one]
      have h := hBound (norm_nonneg _) hField
      rw [hScale, hm] at h
      refine h.trans ?_
      have hAnchor := (noiseCell4_dist_anchor hε hk).trans (add_le_add_left (hε₁.trans hL₁) _)
      have hAnchor' := mul_le_mul_of_nonneg_left hAnchor (show 0 ≤ 66 * Λ * S by positivity)
      have hX' := mul_nonneg (show 0 ≤ 264 * Λ * S by positivity) (norm_nonneg x)
      nlinarith
    · intro x hx
      obtain ⟨k, hk⟩ := exists_mem_noiseCell4_period hε (bridgeGrowingPeriod_pos hε) x hx
      have hField : |ξPer x ω| ≤ 66 * m * (base + 0) := le_of_not_gt fun h =>
        hOff (Or.inr (mem_iUnion.mpr ⟨k, x, hk, by simpa using h⟩))
      refine (hBound (by norm_num) hField).trans ?_
      rw [hm, mul_zero, add_zero]
      nlinarith [mul_nonneg (show 0 ≤ 66 * Λ * S by positivity) (bridgeGrowingPeriod_pos hε).le]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hBsum hAsum).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end PAM4D
