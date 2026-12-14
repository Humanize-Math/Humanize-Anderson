import PAM4D.NoiseEnvelope
import PAM4D.NoiseInterpolation

/-! A four-dimensional chaining bound for continuous white-noise samples. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

private theorem measure_iUnion_le_card_mul {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (E : I → Set Ω) (q : ℝ≥0∞) (h : ∀ i, P (E i) ≤ q) :
    P (⋃ i, E i) ≤ (Fintype.card I : ℝ≥0∞) * q := by
  refine (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum h).trans_eq ?_)
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem chain_pow_lower (n : ℕ) : (4 : ℝ) ^ n ≥ n + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem chain_upper_exp (u : ℝ) (hu : 1 ≤ u) (n : ℕ) :
    Real.exp (-(16 * u * (1 / 2 : ℝ) ^ n / ((1 / 2 : ℝ) ^ n) ^ 2) ^ 2) ≤
      Real.exp (-(u ^ 2)) * ((1 / 131072 : ℝ) ^ n) := by
  have ha : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hU : 0 ≤ u := by linarith
  have hU2 : 1 ≤ u ^ 2 := by nlinarith
  have hTerm : (16 * u * (1 / 2 : ℝ) ^ n / ((1 / 2 : ℝ) ^ n) ^ 2) ^ 2 =
      256 * u ^ 2 * (4 : ℝ) ^ n := by
    rw [show 16 * u * (1 / 2 : ℝ) ^ n / ((1 / 2 : ℝ) ^ n) ^ 2 =
      16 * u * (2 : ℝ) ^ n by
        rw [show ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n by ring,
          ← div_div, mul_div_cancel_right₀ _ ha.ne', div_pow, one_pow, one_div, div_inv_eq_mul]]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hA : 1 + 17 * n ≤ (256 : ℝ) * (4 : ℝ) ^ n := by
    linarith [chain_pow_lower n, Nat.cast_nonneg (α := ℝ) n]
  have hB : u ^ 2 + 17 * n ≤ (256 : ℝ) * u ^ 2 * (4 : ℝ) ^ n := by
    have hC := mul_le_mul_of_nonneg_right hA (sq_nonneg u)
    nlinarith [mul_nonneg (sub_nonneg.mpr hU2) (Nat.cast_nonneg (α := ℝ) n)]
  have hd : Real.exp (-17 : ℝ) ≤ 1 / 131072 := by
    have hOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hExp : (131072 : ℝ) ≤ Real.exp 17 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hOne 17
      rw [← Real.exp_nat_mul] at h
      norm_num at h ⊢
      exact h
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hExp
  calc
    _ ≤ Real.exp (-(u ^ 2) + (-17 : ℝ) * n) := by
      rw [hTerm, Real.exp_le_exp]
      linarith
    _ = Real.exp (-(u ^ 2)) * Real.exp (-17 : ℝ) ^ n := by
      rw [Real.exp_add, mul_comm (-17 : ℝ), Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hd n) (Real.exp_pos _).le

/-- Uniform Gaussian tail on any portion of a metric space with four-dimensional
geometric nets. Only the displayed norm bound on neighboring net increments is
required, so the scale and location of the cell remain arbitrary. -/
theorem WhiteNoiseLaw.continuous_cell_abs_gaussian_tail
    {E Ω T : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [PseudoMetricSpace T]
    {ρ : Measure E} {P : Measure Ω} (W : WhiteNoiseLaw ρ P)
    (D : Set T) (test : T → Lp ℝ 2 ρ) (ξ : T → Ω → ℝ)
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (test x))
    (hCont : ∀ ω, Continuous (fun x => ξ x ω))
    {S R u : ℝ} (hS : 0 < S) (hR : 0 < R) (hu : 1 ≤ u)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (p : (n : ℕ) → J n → T)
    (hNet : ∀ n x, x ∈ D → ∃ j, dist x (p n j) < R * ((1 : ℝ) / 4) ^ n)
    (hCard : ∀ n, Fintype.card (J n) ≤ 256 ^ n)
    (hBase : ∀ j, ‖test (p 0 j)‖ ≤ S)
    (hNear : ∀ n i j, dist (p n i) (p (n + 1) j) <
        R * ((1 : ℝ) / 4) ^ n + R * ((1 : ℝ) / 4) ^ (n + 1) →
      ‖test (p n i) - test (p (n + 1) j)‖ ≤ S * ((1 : ℝ) / 4) ^ n) :
    P {ω | ∃ x ∈ D, 66 * S * u < |ξ x ω|} ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) := by
  classical
  let a (n : ℕ) := ((1 : ℝ) / 2) ^ n
  let r (n : ℕ) := R * ((1 : ℝ) / 4) ^ n
  let b (n : ℕ) := (32 * S * u) * a n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hb (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hra (n : ℕ) : ((1 : ℝ) / 4) ^ n = a n ^ 2 := by
    dsimp [a]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  let B (i : J 0) := {ω | 2 * S * u < |ξ (p 0 i) ω|}
  let A (n : ℕ) (ij : J n × J (n + 1)) :=
    {ω | dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1) ∧
      b n < |ξ (p n ij.1) ω - ξ (p (n + 1) ij.2) ω|}
  have hB (i : J 0) : P (B i) ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2))) := by
    have hSame : ∀ᵐ ω ∂P, ω ∈ B i ↔ ω ∈ {ω | 2 * S * u < |W.evaluate (test (p 0 i)) ω|} := by
      filter_upwards [hξ (p 0 i)] with ω hω
      change (2 * S * u < |ξ (p 0 i) ω|) ↔ _
      rw [hω]
    rw [measure_congr (eventuallyEq_set.2 hSame)]
    have hRatio : 2 * S * u / (2 * S) = u := by field_simp
    simpa only [hRatio] using W.evaluate_abs_gaussian_tail (test (p 0 i)) hS (hBase i)
      (show 0 ≤ 2 * S * u by positivity)
  have hA (n : ℕ) (ij : J n × J (n + 1)) :
      P (A n ij) ≤ ENNReal.ofReal (2 * (Real.exp (-(u ^ 2)) * (1 / 131072 : ℝ) ^ n)) := by
    by_cases h : dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1)
    · let f := test (p n ij.1)
      let g := test (p (n + 1) ij.2)
      have hSame : ∀ᵐ ω ∂P, ω ∈ A n ij ↔ ω ∈ {ω | b n < |W.evaluate f ω - W.evaluate g ω|} := by
        filter_upwards [hξ (p n ij.1), hξ (p (n + 1) ij.2)] with ω h₁ h₂
        change (dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1) ∧
          b n < |ξ (p n ij.1) ω - ξ (p (n + 1) ij.2) ω|) ↔ _
        rw [h₁, h₂]
        simp only [h, true_and, mem_setOf_eq, f, g]
      rw [measure_congr (eventuallyEq_set.2 hSame)]
      have hS' : 0 < S * a n ^ 2 := mul_pos hS (pow_pos (ha n) _)
      have hfg : ‖f - g‖ ≤ S * a n ^ 2 := by rw [← hra]; exact hNear n ij.1 ij.2 h
      refine (W.increment_abs_gaussian_tail f g hS' hfg (hb n)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hRatio : b n / (2 * (S * a n ^ 2)) = 16 * u * a n / (a n ^ 2) := by
        dsimp only [b]
        field_simp [hS.ne', (ha n).ne']
        ring
      rw [hRatio]
      exact chain_upper_exp u hu n
    · simp [A, h]
  have hB' : P (⋃ i, B i) ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2))) := by
    refine (measure_iUnion_le_card_mul P B _ hB).trans ?_
    apply (mul_le_mul_right' (show (Fintype.card (J 0) : ℝ≥0∞) ≤ 1 from by
      exact_mod_cast (show Fintype.card (J 0) ≤ 1 by simpa using hCard 0)) _).trans_eq
    rw [one_mul]
  have hA' (n : ℕ) : P (⋃ ij, A n ij) ≤ ENNReal.ofReal (512 * Real.exp (-(u ^ 2)) * a n) := by
    refine (measure_iUnion_le_card_mul P (A n) _ (hA n)).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hc : (Fintype.card (J n × J (n + 1)) : ℝ) ≤ (256 : ℝ) ^ n * 256 ^ (n + 1) := by
      exact_mod_cast (show Fintype.card (J n × J (n + 1)) ≤ 256 ^ n * 256 ^ (n + 1) from
        Fintype.card_prod (J n) (J (n + 1)) ▸ Nat.mul_le_mul (hCard n) (hCard (n + 1)))
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    dsimp only [a]
    rw [pow_succ]
    calc
      _ = 512 * Real.exp (-(u ^ 2)) * ((256 : ℝ) ^ n * (256 : ℝ) ^ n * (1 / 131072 : ℝ) ^ n) := by ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  have hAsum : P (⋃ n, ⋃ ij, A n ij) ≤ ENNReal.ofReal (1024 * Real.exp (-(u ^ 2))) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hA').trans_eq ?_)
    have hSum : HasSum a 2 := hasSum_geometric_two
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hSum.mul_left _).summable,
      (hSum.mul_left _).tsum_eq]
    congr 1
    ring
  have hSub : {ω | ∃ x ∈ D, 66 * S * u < |ξ x ω|} ⊆ (⋃ i, B i) ∪ ⋃ n, ⋃ ij, A n ij := by
    intro ω hω
    obtain ⟨x, hx, hLarge⟩ := hω
    apply Classical.byContradiction
    intro hOff
    have hFail : ∀ i, |ξ (p 0 i) ω| ≤ 2 * S * u := by
      intro i
      exact le_of_not_gt (fun hi => hOff (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)))
    choose q hq using fun n => hNet n x hx
    have hStep (n : ℕ) : |ξ (p n (q n)) ω - ξ (p (n + 1) (q (n + 1))) ω| ≤ b n := by
      apply le_of_not_gt
      intro hi
      apply hOff (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨(q n, q (n + 1)), ?_⟩⟩))
      exact ⟨(dist_triangle (p n (q n)) x _).trans_lt
        (add_lt_add (by simpa only [dist_comm] using hq n) (hq (n + 1))), hi⟩
    have hBound (n : ℕ) : |ξ (p n (q n)) ω| ≤ 2 * S * u + ∑ j ∈ Finset.range n, b j := by
      induction n with
      | zero => simpa using hFail (q 0)
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have h := abs_sub_abs_le_abs_sub (ξ (p (n + 1) (q (n + 1))) ω) (ξ (p n (q n)) ω)
        rw [abs_sub_comm] at h
        linarith [hStep n]
    have hSums (n : ℕ) : (∑ j ∈ Finset.range n, b j) ≤ 64 * S * u := by
      have hs : HasSum a 2 := hasSum_geometric_two
      let hbs := hs.mul_left (32 * S * u)
      exact (hbs.summable.sum_le_tsum _ (fun j _ => hb j)).trans_eq (hbs.tsum_eq.trans (by ring))
    have hCon : Tendsto (fun n => p n (q n)) atTop (𝓝 x) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      have hR₀ : Tendsto r atTop (𝓝 0) := by
        simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul R
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hR₀).2 ε hε)
      exact ⟨N, fun n hn => (by simpa only [dist_comm] using (hq n).trans (hN n hn))⟩
    have hValue : Tendsto (fun n => |ξ (p n (q n)) ω|) atTop (𝓝 |ξ x ω|) :=
      ((continuous_abs.comp (hCont ω)).continuousAt.tendsto).comp hCon
    apply (not_le_of_gt hLarge)
    exact le_of_tendsto hValue (Eventually.of_forall fun n => by linarith [hBound n, hSums n])
  calc
    _ ≤ P ((⋃ i, B i) ∪ ⋃ n, ⋃ ij, A n ij) := measure_mono hSub
    _ ≤ P (⋃ i, B i) + P (⋃ n, ⋃ ij, A n ij) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2))) + ENNReal.ofReal (1024 * Real.exp (-(u ^ 2))) :=
      add_le_add hB' hAsum
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end PAM4D
