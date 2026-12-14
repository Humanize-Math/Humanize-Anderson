import FixedMass.Model
import PAM4D.NoiseParametrixBound

/-! The microscopic Gaussian truncation error in v9, §2.1.
The cell chaining estimate from the 4D PAM formalization is summed over
an explicit finite cover of the unit torus. -/

open Filter MeasureTheory PAM4D Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorus_cell_count {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    (Fintype.card (Fin 4 → Fin ⌈1 / d⌉₊) : ℝ) ≤ (2 / d) ^ 4 := by
  have hr : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa using hd₁)
  have hceil : (⌈1 / d⌉₊ : ℝ) ≤ 2 / d := by
    rw [show (2 : ℝ) / d = 2 * (1 / d) by ring]
    linarith [Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans hr)]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hceil 4

/-- Uniform upper tail of the physical mollification on the unit torus
with its specified dependence on the cutoff. -/
theorem microscopicNoise_sup_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε R B K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hClear : ε * (2 * (R + 3)) < 1)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : UnitTorus → Ω → ℝ) (hCont : ∀ ω, Continuous (fun z ↦ ξ z ω))
    (hEval : ∀ z, ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε hR hφ hSupport hB z))
    (u : ℝ) (hu : 1 ≤ u) :
    P {ω | ∃ z, 66 * (physicalNoiseScale R B K / ε ^ 2) * u < |ξ z ω|} ≤
      ENNReal.ofReal ((2 / ε) ^ 4 * (1026 * Real.exp (-(u ^ 2)))) := by
  let S := physicalNoiseScale R B K / ε ^ 2
  have hS : 0 < S := div_pos (physicalNoiseScale_pos hR hB₀ hK₀) (sq_pos_of_pos hε)
  let lift (z : Coordinates 4) := ξ (torusProjection4 1 z)
  have hProj : Continuous (torusProjection4 1) :=
    continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hClear' : 3 * ε + ε * R < (1 : ℝ) / 2 := by nlinarith only [hClear]
  obtain ⟨hNorm, hDiff⟩ := physicalPeriodicNoiseTest_bounds (L := 1) le_rfl hε hR hB₀ hK₀
    hClear' hφ hSupport hB hK
  let J := Fin 4 → Fin ⌈(1 : ℝ) / ε⌉₊
  let Bad (k : J) : Set Ω := {ω | ∃ z ∈ noiseCell4 (fun i ↦ ε * (k i : ℕ)) ε,
    66 * S * u < |lift z ω|}
  have hLocal (k : J) : P (Bad k) ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
    W.noiseCell4_abs_gaussian_tail (fun z ↦ microscopicNoiseTest hε hR hφ hSupport hB
      (torusProjection4 1 z)) lift (fun z ↦ hEval (torusProjection4 1 z))
      (fun ω ↦ (hCont ω).comp hProj) hε hS hu hNorm
      (fun z w hzw ↦ hDiff z w hzw.le) _
  have hCover : {ω | ∃ z, 66 * S * u < |ξ z ω|} ⊆ ⋃ k, Bad k := by
    rintro ω ⟨z, hz⟩
    have hRmem : torusRepresentative4 1 z ∈ periodCell 1 := by
      rw [periodCell_eq_pi (by norm_num : (0 : ℝ) < 1)]
      exact mem_pi.mpr fun j _ ↦ by
        simpa only [torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco 1 0 (z j)).2
    obtain ⟨k, hk⟩ := exists_mem_noiseCell4_period hε (by norm_num : (0 : ℝ) < 1)
      (torusRepresentative4 1 z) hRmem
    refine mem_iUnion.mpr ⟨k, _, hk, ?_⟩
    simpa only [lift, torusProjection4_representative] using hz
  calc
    _ ≤ P (⋃ k, Bad k) := measure_mono hCover
    _ ≤ ∑ k : J, P (Bad k) := measure_iUnion_fintype_le P Bad
    _ ≤ ∑ _ : J, ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
      Finset.sum_le_sum fun k _ ↦ hLocal k
    _ = ENNReal.ofReal ((Fintype.card J : ℝ) * (1026 * Real.exp (-(u ^ 2)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ENNReal.ofReal_mul (show 0 ≤ (Fintype.card J : ℝ) by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (unitTorus_cell_count hε hε₁) (by positivity))

/-- The pointwise clamp at (B_0\varepsilon^{-2}) changes the physical
potential with probability at most (e^{-A L}) for small cutoffs. -/
theorem microscopicNoise_truncation_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {R B K strength A : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    (hstrength : 0 < strength) (hA : 0 < A)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : ℝ → UnitTorus → Ω → ℝ) (hCont : ∀ ε ω, Continuous (fun z ↦ ξ ε z ω))
    (hEval : ∀ ε (hε : 0 < ε) z, ξ ε z =ᵐ[P]
      W.evaluate (microscopicNoiseTest hε hR hφ hSupport hB z)) :
    ∃ B₀ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      P {ω | ∃ z, B₀ / ε ^ 2 < |coupling strength ε * ξ ε z ω|} ≤
        ENNReal.ofReal (Real.exp (-A * logCutoff ε)) := by
  let C := physicalNoiseScale R B K
  have hC : 0 < C := physicalNoiseScale_pos hR hB₀ hK₀
  have hA5 : 0 < A + 5 := by linarith
  let B₀ := 66 * C * strength * Real.sqrt (A + 5)
  have hBpos : 0 < B₀ := mul_pos (mul_pos (mul_pos (by norm_num) hC) hstrength)
    (Real.sqrt_pos.mpr hA5)
  have hLog : Tendsto logCutoff (𝓝[>] (0 : ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hPos : 0 < ε := hε
    simp [logCutoff, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hPos.ne']
  refine ⟨B₀, hBpos, ?_⟩
  filter_upwards [physicalPeriodicNoise_cutoff_eventually hR,
    hLog.eventually_ge_atTop (max 1 (Real.log 16416))] with ε hε hL
  obtain ⟨hε₀, hε₁, hClear⟩ := hε
  let L := logCutoff ε
  have hL₁ : 1 ≤ L := (le_max_left 1 _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  let u := Real.sqrt ((A + 5) * L)
  have hu : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hA.le hL₀.le])
  have hu2 : u ^ 2 = (A + 5) * L := Real.sq_sqrt (mul_nonneg hA5.le hL₀.le)
  have hg : 0 < coupling strength ε := div_pos hstrength (Real.sqrt_pos.mpr hL₀)
  have hThreshold : 66 * (C / ε ^ 2) * u = (B₀ / ε ^ 2) / coupling strength ε := by
    dsimp [u, B₀, coupling, L]
    rw [Real.sqrt_mul hA5.le]
    field_simp [hstrength.ne', hε₀.ne']
    ring
  have hTail := microscopicNoise_sup_tail hε₀ hε₁ hR hB₀ hK₀ hClear W hφ hSupport hB hK
    (ξ ε) (hCont ε) (hEval ε hε₀) u hu
  change P {ω | ∃ z, 66 * (C / ε ^ 2) * u < |ξ ε z ω|} ≤ _ at hTail
  have heq : {ω | ∃ z, B₀ / ε ^ 2 < |coupling strength ε * ξ ε z ω|} =
      {ω | ∃ z, 66 * (C / ε ^ 2) * u < |ξ ε z ω|} := by
    ext ω
    simp only [mem_setOf_eq, hThreshold, abs_mul, abs_of_pos hg, div_lt_iff₀ hg, mul_comm]
  rw [heq]
  refine hTail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hεInv : 1 / ε = Real.exp L := by
    exact (Real.exp_log (div_pos zero_lt_one hε₀)).symm
  have hConst : (16416 : ℝ) ≤ Real.exp L :=
    (Real.exp_log (by norm_num : 0 < (16416 : ℝ))) ▸ Real.exp_le_exp.mpr
      ((le_max_right 1 _).trans hL)
  rw [hu2, show 2 / ε = 2 * (1 / ε) by ring, hεInv, mul_pow, ← Real.exp_nat_mul]
  calc
    _ = 16416 * (Real.exp (-(A + 1) * L)) := by
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num,
        show (2 : ℝ) ^ 4 * Real.exp (4 * L) * (1026 * Real.exp (-((A + 5) * L))) =
          16416 * (Real.exp (4 * L) * Real.exp (-((A + 5) * L))) by ring,
        ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp (-(A + 1) * L) :=
      mul_le_mul_of_nonneg_right hConst (Real.exp_pos _).le
    _ = Real.exp (-A * L) := by
      rw [← Real.exp_add]
      congr 1
      ring

end FixedMass
