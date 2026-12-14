import FixedMass.QuadraticTightness
import FixedMass.QuadraticTightnessRandomization
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tightness of the coefficients of random symmetric bilinear forms

Quadratic probes on a seminorm unit ball control bilinear probes by
polarization. Finite randomized probes give uniform weighted matrix
tails, and increasing boxes transfer that estimate to all coefficients.
-/

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace FixedMass

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]

def signedTest (e : ℕ → E) (w : ℕ → ℝ) {N : ℕ} (s : Fin N → Bool) : E :=
  ∑ j : Fin N, (w j * randomSign (s j)) • e j

private theorem seminorm_signedTest_le (p : Seminorm ℝ E) (e : ℕ → E) (w : ℕ → ℝ)
    {N : ℕ} (s : Fin N → Bool) :
    p (signedTest e w s) ≤ ∑ j : Fin N, |w j| * p (e j) := by
  unfold signedTest
  refine (Finset.le_sum_of_subadditive p (map_zero p) (map_add_le_add p) _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul]
  cases h : s j <;> simp [h, randomSign]

def weightedBlock (e : ℕ → E) (w : ℕ → ℝ)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (N : ℕ) (i j : Fin N) : ℝ :=
  (w i * w j) * K (e i) (e j)

theorem signBilinear_weightedBlock (e : ℕ → E) (w : ℕ → ℝ)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {N : ℕ} (s t : Fin N → Bool) :
    signBilinear (weightedBlock e w K N) s t = K (signedTest e w s) (signedTest e w t) := by
  simp only [signBilinear, signLinear, weightedBlock, signedTest,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem symmetric_polarization (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hK : ∀ f g, K f g = K g f) (f g : E) :
    4 * K f g = K (f + g) (f + g) - K (f - g) (f - g) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hK g f]
  ring

private theorem measureReal_bilinear_tail_le
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Ω → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hK : ∀ ω f g, K ω f g = K ω g f)
    {f g : E} {a D : ℝ}
    (hPlus : μ.real {ω | 2 * a < |K ω (f + g) (f + g)|} ≤ D)
    (hMinus : μ.real {ω | 2 * a < |K ω (f - g) (f - g)|} ≤ D) :
    μ.real {ω | a < |K ω f g|} ≤ D + D := by
  classical
  have hsub : {ω | a < |K ω f g|} ⊆
      {ω | 2 * a < |K ω (f + g) (f + g)|} ∪ {ω | 2 * a < |K ω (f - g) (f - g)|} := by
    intro ω hω
    by_contra! h
    have hL : |K ω (f + g) (f + g)| ≤ 2 * a :=
      le_of_not_gt fun h' ↦ h (Or.inl h')
    have hR : |K ω (f - g) (f - g)| ≤ 2 * a :=
      le_of_not_gt fun h' ↦ h (Or.inr h')
    have hPol : 4 * |K ω f g| ≤ |K ω (f + g) (f + g)| + |K ω (f - g) (f - g)| := by
      calc
        _ = |4 * K ω f g| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        _ ≤ _ := by rw [symmetric_polarization (K ω) (hK ω)]; exact abs_sub _ _
    change a < |K ω f g| at hω
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hPlus hMinus))

/-- Polynomially weighted finite matrix tails from an estimate on the
seminorm unit ball. The signs in the proof have deterministic seminorm
control, so there is no exceptional set for the size of the tests. -/
theorem weightedBlock_tail_le_of_quadratic
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Ω → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMeas : ∀ f g, Measurable fun ω ↦ K ω f g)
    (hSymm : ∀ ω f g, K ω f g = K ω g f)
    (p : Seminorm ℝ E) (e : ℕ → E) (w : ℕ → ℝ) {a D : ℝ} (ha : 0 ≤ a)
    (hWeight : ∀ N, (∑ j : Fin N, |w j| * p (e j)) ≤ 1 / 2)
    (hTail : ∀ f, p f ≤ 1 → μ.real {ω | 2 * a < |K ω f f|} ≤ D) (N : ℕ) :
    μ.real {ω | 2 * a ^ 2 < matrixSquaredNorm (weightedBlock e w (K ω) N)} ≤
      36 * (D + D) := by
  refine matrixSquaredNorm_tail_le μ (fun ω ↦ weightedBlock e w (K ω) N)
    (fun j k ↦ ?_) ha (fun s t ↦ ?_)
  · exact (hMeas _ _).const_mul _
  ·
    simp_rw [signBilinear_weightedBlock]
    let f := signedTest e w s
    let g := signedTest e w t
    have hf : p f ≤ 1 / 2 := (seminorm_signedTest_le p e w s).trans (hWeight N)
    have hg : p g ≤ 1 / 2 := (seminorm_signedTest_le p e w t).trans (hWeight N)
    have hPlus : p (f + g) ≤ 1 := (map_add_le_add p f g).trans (by linarith)
    have hMinus : p (f - g) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (map_add_le_add p f (-g)).trans (by rw [map_neg_eq_map p]; linarith)
    exact measureReal_bilinear_tail_le μ K hSymm (hTail _ hPlus) (hTail _ hMinus)

/-- Tightness of finite weighted squared norms bounds all the entries
at once. The proof uses an increasing family of entry events, which
avoids any measurability assumptions on infinite sums of coefficients. -/
theorem weightedEntries_tail_le_of_blocks (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ℕ → ℕ → ℝ) {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hB : ∀ N, μ.real {ω | 2 * a ^ 2 <
      matrixSquaredNorm (fun i j : Fin N ↦ B ω i j)} ≤ D) :
    μ.real {ω | ∃ i j, 2 * a < |B ω i j|} ≤ D := by
  let S (N : ℕ) := {ω | ∃ i j : Fin N, 2 * a < |B ω i j|}
  have hsub (N : ℕ) : μ (S N) ≤ ENNReal.ofReal D := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hD).2
    change μ.real (S N) ≤ D
    have hs : S N ⊆ {ω | 2 * a ^ 2 < matrixSquaredNorm (fun i j : Fin N ↦ B ω i j)} := by
      rintro ω ⟨i, j, h⟩
      have hAbs : (2 * a) ^ 2 < |B ω i j| ^ 2 :=
        (sq_lt_sq₀ (by positivity) (abs_nonneg _)).2 h
      rw [sq_abs] at hAbs
      have hTwo : 2 * a ^ 2 ≤ (2 * a) ^ 2 := by nlinarith
      have hFirst : B ω i j ^ 2 ≤ ∑ k : Fin N, B ω i k ^ 2 :=
        Finset.single_le_sum (fun (k : Fin N) _ ↦ sq_nonneg (B ω i k)) (Finset.mem_univ j)
      have hSecond : (∑ k : Fin N, B ω i k ^ 2) ≤
          matrixSquaredNorm (fun i j : Fin N ↦ B ω i j) :=
        Finset.single_le_sum (fun (l : Fin N) _ ↦
          Finset.sum_nonneg fun (k : Fin N) _ ↦ sq_nonneg (B ω l k)) (Finset.mem_univ i)
      have hsum := hFirst.trans hSecond
      exact (hTwo.trans_lt hAbs).trans_le hsum
    exact (measureReal_mono hs).trans (hB N)
  have hmono : Monotone S := by
    intro N M hNM ω hω
    obtain ⟨i, j, hi⟩ := hω
    exact ⟨i.castLE hNM, j.castLE hNM, hi⟩
  have hcover : {ω | ∃ i j, 2 * a < |B ω i j|} = ⋃ N, S N := by
    ext ω
    constructor
    · rintro ⟨i, j, h⟩
      exact mem_iUnion.mpr ⟨max i j + 1,
        ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩,
        ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩, h⟩
    · intro h
      obtain ⟨_, i, j, hi⟩ := mem_iUnion.mp h
      exact ⟨i, j, hi⟩
  rw [hcover]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hD).1
  rw [hmono.measure_iUnion]
  exact iSup_le hsub

/-- Polynomial growth bounds, in probability, simultaneously at all
indices. The weight assumption is the summability of one inverse power
of the Fourier weights, as on a finite-dimensional torus. -/
theorem quadraticTail_polynomial_growth [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BaireSpace E] [SequentialSpace E]
    {I : Type*} {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) (hMono : Monotone p)
    (e : ℕ → E) (weight : ℕ → ℝ) (hw : ∀ j, 1 ≤ weight j)
    (hBasis : ∀ k j, p k (e j) ≤ weight j ^ k)
    {q : ℕ} (hq : Summable fun j ↦ (weight j ^ q)⁻¹)
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : I → Ω → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMeas : ∀ i f g, Measurable fun ω ↦ K i ω f g)
    (hCont : ∀ i ω, Continuous fun f ↦ K i ω f f)
    (hSymm : ∀ i ω f g, K i ω f g = K i ω g f)
    {η : ℝ} (hη : 0 ≤ η)
    (hTight : ∀ f, ∃ M : ℕ, ∀ i, μ.real {ω | (M : ℝ) < |K i ω f f|} ≤ η) :
    ∃ (d M : ℕ), ∀ i, μ.real {ω |
        ∃ j k, (M : ℝ) * (weight j * weight k) ^ d < |K i ω (e j) (e k)|} ≤ 216 * η := by
  have hTight' (f : E) : ∃ M : ℕ, ∀ i, μ {ω | (M : ℝ) < |K i ω f f|} ≤ ENNReal.ofReal η := by
    obtain ⟨M, hM⟩ := hTight f
    exact ⟨M, fun i ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hη).2 (hM i)⟩
  have hQuadratic (i : I) (f₀ f : E) (ω : Ω) : 2 * K i ω f f =
      K i ω (f₀ + f) (f₀ + f) + K i ω (f₀ - f) (f₀ - f) - 2 * K i ω f₀ f₀ := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have hHomogeneous (i : I) (a : ℝ) (f : E) (ω : Ω) :
      K i ω (a • f) (a • f) = a ^ 2 * K i ω f f := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨k, A, hA, hUnit⟩ :=
    quadraticTail_uniform_seminorm hp hMono μ hCont hQuadratic hHomogeneous hTight'
  let a := A / 2
  let d := k + q
  let T := ∑' j, (weight j ^ q)⁻¹
  let c := (2 * (|T| + 1))⁻¹
  let w (j : ℕ) := c / weight j ^ d
  have hρ (j : ℕ) : 0 < weight j := lt_of_lt_of_le zero_lt_one (hw j)
  have hc : 0 < c := by dsimp [c]; positivity
  have hwp (j : ℕ) : 0 < w j := div_pos hc (pow_pos (hρ j) _)
  have hWeights (N : ℕ) : (∑ j : Fin N, |w j| * p k (e j)) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ j : Fin N, c * (weight j ^ q)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_of_pos (hwp j)]
        refine (mul_le_mul_of_nonneg_left (hBasis k j) (hwp j).le).trans_eq ?_
        dsimp only [w, d]
        rw [pow_add]
        field_simp [ne_of_gt (hρ j)] <;> ring
      _ = c * ∑ j ∈ Finset.range N, (weight j ^ q)⁻¹ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (weight j ^ q)⁻¹) N
      _ ≤ c * T := mul_le_mul_of_nonneg_left
        (hq.sum_le_tsum _ (fun j _ ↦ inv_nonneg.mpr (pow_nonneg (hρ j).le _))) hc.le
      _ ≤ 1 / 2 := by
        dsimp [c]
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith [le_abs_self T]
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * a / c ^ 2)
  refine ⟨d, M, ?_⟩
  intro i
  have hUnitReal (f : E) (hf : p k f ≤ 1) : μ.real {ω | 2 * a < |K i ω f f|} ≤ 3 * η := by
    have h := hUnit f hf i
    have hEq : 2 * a = A := by dsimp [a]; ring
    rw [hEq, ← ENNReal.ofReal_add hη hη, ← ENNReal.ofReal_add (by positivity) hη] at *
    have hr := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).1 h
    change μ.real {ω | A < |K i ω f f|} ≤ η + η + η at hr
    linarith
  let B (ω : Ω) (j l : ℕ) := (w j * w l) * K i ω (e j) (e l)
  have hTail' : μ.real {ω | ∃ j l, 2 * a < |B ω j l|} ≤ 216 * η := by
    apply weightedEntries_tail_le_of_blocks μ B (by dsimp [a]; positivity) (by positivity)
    intro N
    refine (weightedBlock_tail_le_of_quadratic μ (K i) (hMeas i) (hSymm i)
      (p k) e w (show 0 ≤ a from by dsimp [a]; positivity) hWeights hUnitReal N).trans_eq ?_
    ring
  refine (measureReal_mono ?_).trans hTail'
  rintro ω ⟨j, l, h⟩
  refine ⟨j, l, ?_⟩
  have hρpow : 0 < (weight j * weight l) ^ d := pow_pos (mul_pos (hρ j) (hρ l)) _
  have hCoef : w j * w l = c ^ 2 / (weight j * weight l) ^ d := by
    rw [mul_pow]
    dsimp [w]
    field_simp [ne_of_gt (hρ j), ne_of_gt (hρ l)] <;> ring
  have hB : |B ω j l| = c ^ 2 / (weight j * weight l) ^ d * |K i ω (e j) (e l)| := by
    rw [abs_mul, abs_of_pos (mul_pos (hwp _) (hwp _)), hCoef]
  rw [hB]
  calc
    _ = (c ^ 2 / (weight j * weight l) ^ d) *
        (2 * a / c ^ 2 * (weight j * weight l) ^ d) := by
      field_simp [hc.ne', hρpow.ne'] <;> ring
    _ ≤ (c ^ 2 / (weight j * weight l) ^ d) *
        ((M : ℝ) * (weight j * weight l) ^ d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hρpow.le) (by positivity)
    _ < _ := mul_lt_mul_of_pos_left h (div_pos (by positivity) hρpow)

end
end FixedMass
