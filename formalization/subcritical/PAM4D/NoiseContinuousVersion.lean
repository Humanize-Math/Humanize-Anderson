import PAM4D.NoiseInterpolation
import PAM4D.NoiseSampleMoments
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Continuous sample versions of the physical mollified white noise

The compact torus has an explicit geometric grid of cardinality
(256^n). Its covering radius and the Lipschitz test bound give
continuous sample versions via finite interpolation.
-/

open Filter MeasureTheory Set
open scoped BigOperators ContinuousMap ENNReal NNReal

noncomputable section

namespace PAM4D

private abbrev NoiseGrid (n : ℕ) := Fin 4 → Fin (4 ^ n)

private def noiseGridPoint (L : ℝ) (n : ℕ) (j : NoiseGrid n) : PAMTorus L :=
  torusProjection4 L fun i ↦ (L / (4 : ℝ) ^ n) * (j i : ℕ)

private theorem noiseGridPoint_cover (L : ℝ) [hL : Fact (0 < L)] (n : ℕ) (x : PAMTorus L) :
    ∃ k : NoiseGrid n, dist x (noiseGridPoint L n k) < (2 * L) * ((1 : ℝ) / 4) ^ n := by
  let u := torusRepresentative4 L x
  let r := L / (4 : ℝ) ^ n
  have hL₀ : 0 < L := hL.out
  have hr : 0 < r := by dsimp [r]; positivity
  have hu (j : Fin 4) : u j ∈ Ico (0 : ℝ) L := by
    simpa only [u, torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco L 0 (x j)).2
  have hr4 : r * (4 : ℝ) ^ n = L := by dsimp [r]; field_simp
  have hratio (j : Fin 4) : u j / r < (4 : ℝ) ^ n :=
    (div_lt_iff₀ hr).mpr (by rw [mul_comm, hr4]; exact (hu j).2)
  let k (j : Fin 4) : Fin (4 ^ n) := ⟨⌊u j / r⌋₊,
    Nat.floor_lt (div_nonneg (hu j).1 hr.le) |>.mpr (by exact_mod_cast hratio j)⟩
  let v : Coordinates 4 := fun j ↦ r * (k j : ℕ)
  have hUV (j : Fin 4) : |u j - v j| ≤ r := by
    have hLo := Nat.floor_le (div_nonneg (hu j).1 hr.le)
    have hHi := Nat.lt_floor_add_one (u j / r)
    have hlo := (le_div_iff₀ hr).mp hLo
    have hhi := (div_lt_iff₀ hr).mp hHi
    rw [abs_of_nonneg (show 0 ≤ u j - v j by
      change 0 ≤ u j - r * (⌊u j / r⌋₊ : ℝ)
      linarith only [hlo, show (⌊u j / r⌋₊ : ℝ) * r = r * (⌊u j / r⌋₊ : ℝ) by ring])]
    change u j - r * (⌊u j / r⌋₊ : ℝ) ≤ r
    linarith only [hhi, show ((⌊u j / r⌋₊ : ℝ) + 1) * r = r * (⌊u j / r⌋₊ : ℝ) + r by ring]
  have hNorm : ‖torusProjection4 L (u - v)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j ↦ ?_
    exact (show ‖torusProjection4 L (u - v) j‖ ≤ ‖(u - v) j‖ from
      QuotientAddGroup.norm_mk_le_norm).trans (hUV j)
  refine ⟨k, ?_⟩
  have hx : torusProjection4 L u = x := torusProjection4_representative L x
  change dist x (torusProjection4 L v) < _
  rw [dist_eq_norm, ← hx, ← torusProjection4_sub]
  refine hNorm.trans_lt ?_
  have hEq : (2 * L) * ((1 : ℝ) / 4) ^ n = 2 * r := by
    dsimp [r]
    rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc]
  rw [hEq]
  linarith

private theorem noiseGrid_card (n : ℕ) : Fintype.card (NoiseGrid n) ≤ 256 ^ n := by
  change Fintype.card (Fin 4 → Fin (4 ^ n)) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, mul_comm n 4,
    Nat.pow_mul]

/-- Every sample of the chosen version is continuous. The modification
on the null set of failed uniform convergence retains all point laws. -/
theorem exists_continuous_mollifiedNoiseVersion {L B : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    {K : ℝ≥0} (hK : LipschitzWith K φ) :
    ∃ ξ : PAMTorus L → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      (∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x)) ∧
      ∀ ω, Continuous (fun x ↦ ξ x ω) := by
  classical
  have hLip := mollifierNoiseTest_lipschitz_bound hφ hB hK
  have hL₀ : 0 < L := Fact.out
  obtain ⟨Z, hZ, hVersion, hCont⟩ :=
    W.continuous_version_of_geometric_nets (R := 2 * L) (A := (K : ℝ) * L ^ 2)
      (by positivity) (mul_pos (by norm_num) hL₀) hLip (noiseGridPoint L) (noiseGridPoint_cover L) noiseGrid_card
  obtain ⟨N, hN, hNM, hNN⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  let ξ (x : PAMTorus L) (ω : Ω) := if ω ∈ N then 0 else Z (x, ω)
  have hOff : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa only [not_not] using hNN)
  have hξ : Measurable (Function.uncurry ξ) := by
    change Measurable (fun z : PAMTorus L × Ω ↦ if z.2 ∈ N then (0 : ℝ) else Z z)
    exact Measurable.ite (measurable_snd hNM) measurable_const hZ
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro x
    filter_upwards [hOff, hVersion x] with ω hw hv
    simpa only [ξ, if_neg hw] using hv
  · intro ω
    by_cases h : ω ∈ N
    · simpa only [ξ, if_pos h] using (continuous_const : Continuous (fun _ : PAMTorus L ↦ (0 : ℝ)))
    · have hcont : Continuous (fun x : PAMTorus L ↦ Z (x, ω)) := by
        by_contra hb
        exact h (hN hb)
      simpa only [ξ, if_neg h] using hcont

theorem periodizedTorusRealMollifier_lipschitz {L R : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) :
    ∃ K : ℝ≥0, LipschitzWith K (torusRealMollifier L φ) := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc le_rfl
  have hK' : LipschitzWith K (fun x => (φ x : ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hK |>.weaken (by simp)
  have hSupp' (x : Coordinates 4) (hx : R < ‖x‖) : (φ x : ℂ) = 0 := by
    rw [hSupport x hx, Complex.ofReal_zero]
  have hLip := torusPeriodizedMollifier_lipschitz hL hR hK' hSupp'
  refine ⟨2 * (mollifierStencil 4 R).card * K, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  refine le_trans ?_ (hLip.dist_le_mul x y)
  rw [torusRealMollifier, torusRealMollifier, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- The spatially periodized physical mollifier admits one jointly
measurable noise realization with continuous sample functions. -/
theorem exists_continuous_periodizedWhiteNoise {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B) :
    ∃ ξ : PAMTorus L → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      (∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hBound) x)) ∧
      ∀ ω, Continuous (fun x ↦ ξ x ω) := by
  obtain ⟨_, hLip⟩ := periodizedTorusRealMollifier_lipschitz hL hR hφ hc hSupport
  exact exists_continuous_mollifiedNoiseVersion W
    (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
    (torusRealMollifier_abs_le hL hR hSupport hBound) hLip

/-- A continuous torus version, viewed as a random element of the sup norm
space, admits all the moments needed for polynomial domination. -/
theorem exists_mollifiedNoiseSampleMoments {L B : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    {K : ℝ≥0} (hK : LipschitzWith K φ) :
    ∃ A : Ω → C(PAMTorus L, ℂ), StronglyMeasurable A ∧
      Measurable (Function.uncurry fun x ω ↦ A ω x) ∧
      (∀ x, (fun ω ↦ A ω x) =ᵐ[P] fun ω ↦ (W.evaluate (mollifierNoiseTest hφ hB x) ω : ℂ)) ∧
      ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P := by
  obtain ⟨ξ, hξ, hVersion, hCont⟩ := exists_continuous_mollifiedNoiseVersion W hφ hB hK
  let A (ω : Ω) : C(PAMTorus L, ℂ) :=
    ⟨fun x ↦ (ξ x ω : ℂ), Complex.continuous_ofReal.comp (hCont ω)⟩
  have hAM : Measurable (Function.uncurry fun x ω ↦ A ω x) := Complex.continuous_ofReal.measurable.comp hξ
  have hEval (x : PAMTorus L) : Measurable (fun ω ↦ A ω x) := hAM.comp measurable_prodMk_left
  refine ⟨A, continuousSample_stronglyMeasurable A hEval, hAM,
    fun x ↦ (hVersion x).mono fun _ h ↦ congrArg Complex.ofReal h, ?_⟩
  let F := mollifierNoiseTest hφ hB
  let D := (K : ℝ) * L ^ 2
  let S := 1 + ‖F 0‖ + 3 * L * D
  have hL : 0 < L := Fact.out
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hB0 (j : NoiseGrid 0) : ‖F (noiseGridPoint L 0 j)‖ ≤ S := by
    have hzero : noiseGridPoint L 0 j = 0 := by
      have hj (i : Fin 4) : (j i : ℕ) = 0 := by
        have hji := (j i).2
        norm_num at hji
        omega
      ext i
      simp [noiseGridPoint, torusProjection4, hj i]
    rw [hzero]
    dsimp [S]
    linarith only [mul_nonneg (show 0 ≤ 3 * L by positivity) hD]
  have hNear (n : ℕ) (i : NoiseGrid n) (j : NoiseGrid (n + 1))
      (h : dist (noiseGridPoint L n i) (noiseGridPoint L (n + 1) j) <
        (2 * L) * (1 / 4 : ℝ) ^ n + (2 * L) * (1 / 4 : ℝ) ^ (n + 1)) :
      ‖F (noiseGridPoint L n i) - F (noiseGridPoint L (n + 1) j)‖ ≤ S * (1 / 4 : ℝ) ^ n := by
    refine (mollifierNoiseTest_lipschitz_bound hφ hB hK _ _).trans ?_
    change D * dist _ _ ≤ _
    have hR : (2 * L) * (1 / 4 : ℝ) ^ n + (2 * L) * (1 / 4 : ℝ) ^ (n + 1) ≤ 3 * L * (1 / 4 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith only [mul_nonneg hL.le (show 0 ≤ (1 / 4 : ℝ) ^ n by positivity)]
    have hS' : 3 * L * D ≤ S := by dsimp [S]; linarith [norm_nonneg (F 0)]
    calc
      _ ≤ D * (3 * L * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (h.le.trans hR) hD
      _ = (3 * L * D) * (1 / 4 : ℝ) ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hS' (by positivity)
  have hTail (r : ℝ) (hr : 66 * S ≤ r) :
      P {ω | r < ‖A ω‖} ≤ ENNReal.ofReal (1026 * Real.exp (-(r / (66 * S)) ^ 2)) := by
    let u := r / (66 * S)
    have hScale : 0 < 66 * S := by positivity
    have hu : 1 ≤ u := (le_div_iff₀ hScale).mpr (by simpa only [one_mul] using hr)
    have heq : 66 * S * u = r := mul_div_cancel₀ _ hScale.ne'
    refine (measure_mono ?_).trans (W.continuous_cell_abs_gaussian_tail univ F ξ hVersion hCont hS
      (show 0 < 2 * L by positivity) hu (noiseGridPoint L) (fun n x _ ↦ noiseGridPoint_cover L n x)
      noiseGrid_card hB0 hNear)
    intro ω hω
    by_contra h
    have hAx (x : PAMTorus L) : ‖A ω x‖ ≤ r := by
      apply le_of_not_gt
      intro h'
      apply h
      refine ⟨x, trivial, ?_⟩
      change 66 * S * u < |ξ x ω|
      rw [heq]
      simpa only [A, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs] using h'
    exact (not_le_of_gt (show r < ‖A ω‖ from hω))
      ((ContinuousMap.norm_le _ (hScale.le.trans hr)).mpr hAx)
  exact integrable_one_add_pow_of_gaussian_tail (continuousSample_norm_measurable A hEval)
    (fun _ ↦ norm_nonneg _) (K := 66 * S) (by positivity) (by norm_num) hTail

/-- The actual periodized Euclidean mollifier gives a strongly measurable
continuous sample with every sup-norm polynomial moment. -/
theorem exists_periodizedWhiteNoiseSampleMoments {L R B : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hL : 1 ≤ L) (hR : 0 ≤ R) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B) :
    ∃ A : Ω → C(PAMTorus L, ℂ), StronglyMeasurable A ∧
      Measurable (Function.uncurry fun x ω ↦ A ω x) ∧
      (∀ x, (fun ω ↦ A ω x) =ᵐ[P] fun ω ↦ (W.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hBound) x) ω : ℂ)) ∧
      ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P := by
  obtain ⟨_, hLip⟩ := periodizedTorusRealMollifier_lipschitz hL hR hφ hc hSupport
  exact exists_mollifiedNoiseSampleMoments W
    (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
    (torusRealMollifier_abs_le hL hR hSupport hBound) hLip

end PAM4D
