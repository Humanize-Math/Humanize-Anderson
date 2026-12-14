import PAM4D.NoiseLinear
import PAM4D.JointVersion

/-!
# Continuous finite approximations of the mollified field

Distance cutoffs form a partition of unity subordinate to a finite
metric net. White-noise samples at the net points give continuous
approximants. Their consecutive uniform errors are controlled by
increments between nearby net points only.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

variable {T Ω : Type*} [PseudoMetricSpace T] [CompactSpace T]
  [MeasurableSpace T] [OpensMeasurableSpace T] [MeasurableSpace Ω]

/-- In the continuous interpolant only centers within the covering
radius have positive weight. -/
def noiseNetWeight {I : Type*} [Fintype I] (r : ℝ) (p : I → T) (i : I) (x : T) : ℝ :=
  max 0 (r - dist x (p i)) / ∑ j, max 0 (r - dist x (p j))

omit [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] in
private theorem noiseNetWeight_denominator_pos {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    (hnet : ∀ x, ∃ i, dist x (p i) < r) (x : T) :
    0 < ∑ j, max 0 (r - dist x (p j)) := by
  obtain ⟨i, hi⟩ := hnet x
  have h : 0 < max 0 (r - dist x (p i)) := (sub_pos.mpr hi).trans_le (le_max_right _ _)
  exact h.trans_le (Finset.single_le_sum (fun j _ ↦ le_max_left (0 : ℝ) (r - dist x (p j)))
    (Finset.mem_univ _))

omit [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem noiseNetWeight_nonneg {I : Type*} [Fintype I] (r : ℝ) (p : I → T) (i : I) (x : T) :
    0 ≤ noiseNetWeight r p i x :=
  div_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)

omit [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem noiseNetWeight_sum {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    (hnet : ∀ x, ∃ i, dist x (p i) < r) (x : T) :
    ∑ i, noiseNetWeight r p i x = 1 := by
  simp only [noiseNetWeight, ← Finset.sum_div]
  exact div_self (noiseNetWeight_denominator_pos hnet x).ne'

omit [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem noiseNetWeight_eq_zero_of_ge {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    {i : I} {x : T} (h : r ≤ dist x (p i)) :
    noiseNetWeight r p i x = 0 := by
  rw [noiseNetWeight, max_eq_left (sub_nonpos.mpr h), zero_div]

omit [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem noiseNetWeight_continuous {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    (hnet : ∀ x, ∃ i, dist x (p i) < r) (i : I) :
    Continuous (noiseNetWeight r p i) := by
  have hc (j : I) : Continuous (fun x ↦ max 0 (r - dist x (p j))) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  exact (hc i).div (continuous_finset_sum _ (fun j _ ↦ hc j))
    (fun x ↦ (noiseNetWeight_denominator_pos hnet x).ne')

/-- Continuous barycentric interpolant of site values. -/
def noiseNetInterpolant {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    (hnet : ∀ x, ∃ i, dist x (p i) < r) (V : I → ℝ) : C(T, ℝ) where
  toFun := fun x ↦ ∑ i, noiseNetWeight r p i x * V i
  continuous_toFun := continuous_finset_sum _ fun i _ ↦
    (noiseNetWeight_continuous hnet i).mul continuous_const

theorem noiseNetInterpolant_jointMeasurable {I : Type*} [Fintype I] {r : ℝ} {p : I → T}
    (hnet : ∀ x, ∃ i, dist x (p i) < r) {V : I → Ω → ℝ} (hV : ∀ i, Measurable (V i)) :
    Measurable (fun z : T × Ω ↦ noiseNetInterpolant hnet (fun i ↦ V i z.2) z.1) :=
  Finset.measurable_sum _ fun i _ ↦ ((noiseNetWeight_continuous hnet i).measurable.comp measurable_fst).mul
    ((hV i).comp measurable_snd)

/-- A bound for the uniform difference between two interpolants in terms
of the increments between nearby centers. -/
theorem noiseNetInterpolant_dist_le {I J : Type*} [Fintype I] [Fintype J]
    {r s b : ℝ} {p : I → T} {q : J → T}
    (hp : ∀ x, ∃ i, dist x (p i) < r) (hq : ∀ x, ∃ j, dist x (q j) < s)
    {V : I → ℝ} {U : J → ℝ} (hb : 0 ≤ b)
    (hClose : ∀ i j, dist (p i) (q j) < r + s → |V i - U j| ≤ b) :
    dist (noiseNetInterpolant hp V) (noiseNetInterpolant hq U) ≤ b := by
  apply (ContinuousMap.dist_le hb).mpr
  intro x
  let a (i : I) := noiseNetWeight r p i x
  let d (j : J) := noiseNetWeight s q j x
  have ha (i : I) : 0 ≤ a i := noiseNetWeight_nonneg _ _ _ _
  have hd (j : J) : 0 ≤ d j := noiseNetWeight_nonneg _ _ _ _
  have haSum : ∑ i, a i = 1 := noiseNetWeight_sum hp x
  have hdSum : ∑ j, d j = 1 := noiseNetWeight_sum hq x
  have he : (∑ i, a i * V i) - (∑ j, d j * U j) =
      ∑ i, ∑ j, (a i * d j) * (V i - U j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have H₁ (i : I) : (∑ j, a i * d j * V i) = a i * V i := by
      simp_rw [mul_right_comm (a i), ← Finset.mul_sum, hdSum, mul_one]
    have H₂ (i : I) : (∑ j, a i * d j * U j) = a i * ∑ j, d j * U j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [H₁, H₂, ← Finset.sum_mul, haSum, one_mul]
  change dist (∑ i, a i * V i) (∑ j, d j * U j) ≤ b
  rw [Real.dist_eq, he]
  calc
    _ ≤ ∑ i, ∑ j, |(a i * d j) * (V i - U j)| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, a i * d j * b := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (mul_nonneg (ha i) (hd j))]
      by_cases h : r ≤ dist x (p i) ∨ s ≤ dist x (q j)
      · rcases h with h | h
        · rw [show a i = 0 from noiseNetWeight_eq_zero_of_ge h, zero_mul, zero_mul, zero_mul]
        · rw [show d j = 0 from noiseNetWeight_eq_zero_of_ge h, mul_zero, zero_mul, zero_mul]
      · push_neg at h
        have hdist := (dist_triangle (p i) x (q j)).trans_lt
          (add_lt_add (by simpa only [dist_comm] using h.1) h.2)
        exact mul_le_mul_of_nonneg_left (hClose i j hdist) (mul_nonneg (ha _) (hd _))
    _ = b := by
      simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hdSum, one_mul, haSum]

private theorem measure_abs_tail_pow (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    {p : ℕ} {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hi : Integrable (fun ω ↦ |X ω| ^ p) P)
    (hBound : (∫ ω, |X ω| ^ p ∂P) ≤ b * r ^ p) :
    P {ω | r < |X ω|} ≤ ENNReal.ofReal b := by
  let d := ENNReal.ofReal (r ^ p)
  let F (ω : Ω) := ENNReal.ofReal (|X ω| ^ p)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hd' : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSub : {ω | r < |X ω|} ⊆ {ω | d ≤ F ω} :=
    fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hω.le p)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hX).pow_const p)
  have hI : (∫⁻ ω, F ω ∂P) ≤ ENNReal.ofReal b * d := by
    change (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_le_ofReal hBound
  exact (measure_mono hSub).trans ((meas_ge_le_lintegral_div hF.aemeasurable hd hd').trans
    ((ENNReal.div_le_div_right hI d).trans_eq (ENNReal.mul_div_cancel_right hd hd')))

private theorem summable_geometric_ofReal_lt_top {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal (a * r ^ n)) < ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ha (pow_nonneg hr _))
    ((summable_geometric_of_lt_one hr hr₁).mul_left a)]
  exact ENNReal.ofReal_lt_top

section WhiteNoise

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} {P : Measure Ω}

/-- A geometric four-dimensional covering suffices for continuous
sample versions of a Lipschitz family of white-noise tests. The proof
uses the second moment at a fixed point and the twentieth moment for
the uniform differences between consecutive interpolants. -/
theorem WhiteNoiseLaw.continuous_version_of_geometric_nets (W : WhiteNoiseLaw ρ P)
    {test : T → Lp ℝ 2 ρ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hLip : ∀ x y, ‖test x - test y‖ ≤ A * dist x y)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (p : (n : ℕ) → J n → T)
    (hNet : ∀ n x, ∃ i, dist x (p n i) < R * ((1 : ℝ) / 4) ^ n)
    (hCard : ∀ n, Fintype.card (J n) ≤ 256 ^ n) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧
      (∀ x, (fun ω ↦ Z (x, ω)) =ᵐ[P] W.evaluate (test x)) ∧
      ∀ᵐ ω ∂P, Continuous (fun x ↦ Z (x, ω)) := by
  let a (n : ℕ) := ((1 : ℝ) / 2) ^ n
  let r (n : ℕ) := R * ((1 : ℝ) / 4) ^ n
  let Y (n : ℕ) (ω : Ω) : C(T, ℝ) :=
    noiseNetInterpolant (hNet n) (fun i ↦ W.evaluate (test (p n i)) ω)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hra (n : ℕ) : r n = R * a n ^ 2 := by
    dsimp [r, a]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hY (n : ℕ) : Measurable (fun z : T × Ω ↦ Y n z.2 z.1) :=
    noiseNetInterpolant_jointMeasurable (hNet n) fun i ↦ W.measurable_evaluate _
  have hErr (x : T) (n : ℕ) :
      P {ω | a n < dist (Y n ω x) (W.evaluate (test x) ω)} ≤
        ENNReal.ofReal ((A * R) ^ 2 * a n ^ 2) := by
    have h := W.barycentric_evaluation_error Finset.univ (fun i ↦ noiseNetWeight (r n) (p n) i x)
      (fun i ↦ test (p n i)) (test x) (D := A * r n)
      (fun i _ ↦ noiseNetWeight_nonneg _ _ _ _) (noiseNetWeight_sum (hNet n) x)
      (fun i _ hi ↦ by
        have hdist : dist (p n i) x < r n := by
          rw [dist_comm]
          exact lt_of_not_ge (fun h ↦ hi.ne' (noiseNetWeight_eq_zero_of_ge h))
        exact (hLip _ _).trans (mul_le_mul_of_nonneg_left hdist.le hA))
    have hD (ω : Ω) : Y n ω x = ∑ i, noiseNetWeight (r n) (p n) i x * W.evaluate (test (p n i)) ω :=
      rfl
    let X (ω : Ω) := Y n ω x - W.evaluate (test x) ω
    have hm : Measurable X :=
      ((hY n).comp (measurable_const.prodMk measurable_id)).sub (W.measurable_evaluate _)
    have hi : Integrable (fun ω ↦ |X ω| ^ 2) P := by simpa only [X, hD, sq_abs] using h.1
    have hI : (∫ ω, |X ω| ^ 2 ∂P) ≤ ((A * R) ^ 2 * a n ^ 2) * a n ^ 2 := by
      refine (show (∫ ω, |X ω| ^ 2 ∂P) ≤ (A * r n) ^ 2 by
        simpa only [X, hD, sq_abs] using h.2).trans_eq ?_
      rw [hra]
      ring
    simpa only [Real.dist_eq, X] using measure_abs_tail_pow P hm (ha n) (by positivity) hi hI
  let B := (uvPairingCount 10 : ℝ) * (2 * A * R) ^ 20
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hNear (n : ℕ) (i : J n) (j : J (n + 1))
      (hij : dist (p n i) (p (n + 1) j) < r n + r (n + 1)) :
      P {ω | a n < |W.evaluate (test (p n i)) ω - W.evaluate (test (p (n + 1) j)) ω|} ≤
        ENNReal.ofReal (B * a n ^ 20) := by
    let f := test (p n i)
    let g := test (p (n + 1) j)
    have hNext : r (n + 1) ≤ r n := by
      dsimp [r]
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hfg : ‖f - g‖ ≤ (2 * A * R) * a n ^ 2 := by
      refine (hLip _ _).trans ?_
      have h := mul_le_mul_of_nonneg_left (hij.le.trans (add_le_add_left hNext _)) hA
      rw [hra n] at h
      linarith
    have hI := W.increment_even_abs f g 10
    have hm : Measurable (fun ω ↦ W.evaluate f ω - W.evaluate g ω) :=
      (W.measurable_evaluate f).sub (W.measurable_evaluate g)
    refine measure_abs_tail_pow P hm (ha n) (by positivity) hI.1 ?_
    rw [hI.2]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfg 20)
      (by positivity : 0 ≤ (uvPairingCount 10 : ℝ))
    exact h.trans_eq (by dsimp only [B]; ring)
  have hStep (n : ℕ) : P {ω | a n < dist (Y n ω) (Y (n + 1) ω)} ≤
      ENNReal.ofReal (256 * B * a n ^ 4) := by
    let E (ij : J n × J (n + 1)) :=
      {ω | dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1) ∧
        a n < |W.evaluate (test (p n ij.1)) ω - W.evaluate (test (p (n + 1) ij.2)) ω|}
    have hSub : {ω | a n < dist (Y n ω) (Y (n + 1) ω)} ⊆ ⋃ ij, E ij := by
      intro ω hω
      by_contra hn
      have hClose (i : J n) (j : J (n + 1)) (hij : dist (p n i) (p (n + 1) j) < r n + r (n + 1)) :
          |W.evaluate (test (p n i)) ω - W.evaluate (test (p (n + 1) j)) ω| ≤ a n := by
        by_contra! h
        exact hn (Set.mem_iUnion.mpr ⟨(i, j), hij, h⟩)
      exact (not_le_of_gt hω) (noiseNetInterpolant_dist_le (hNet n) (hNet (n + 1)) (ha n).le hClose)
    have hE (ij : J n × J (n + 1)) : P (E ij) ≤ ENNReal.ofReal (B * a n ^ 20) := by
      by_cases h : dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1)
      · exact (measure_mono (fun _ hw ↦ hw.2)).trans (hNear n ij.1 ij.2 h)
      · simp [E, h]
    have hNum : (Fintype.card (J n × J (n + 1)) : ℝ) * (B * a n ^ 20) ≤ 256 * B * a n ^ 4 := by
      have hCard' : Fintype.card (J n × J (n + 1)) ≤ 256 ^ n * 256 ^ (n + 1) := by
        rw [Fintype.card_prod]
        exact Nat.mul_le_mul (hCard n) (hCard (n + 1))
      have hCast : (Fintype.card (J n × J (n + 1)) : ℝ) ≤ (256 : ℝ) ^ n * 256 ^ (n + 1) := by
        exact_mod_cast hCard'
      refine (mul_le_mul_of_nonneg_right hCast (by positivity)).trans_eq ?_
      have hA2 : (256 : ℝ) ^ n * a n ^ 8 = 1 := by
        dsimp [a]
        rw [← pow_mul, mul_comm n 8, pow_mul, ← mul_pow]
        norm_num
      calc
        _ = 256 * B * a n ^ 4 * ((256 ^ n * a n ^ 8) * (256 ^ n * a n ^ 8)) := by
          rw [pow_succ (256 : ℝ) n]
          ring
        _ = _ := by rw [hA2, one_mul, mul_one]
    calc
      _ ≤ ∑' ij, P (E ij) := (measure_mono hSub).trans (measure_iUnion_le E)
      _ ≤ ∑' _ : J n × J (n + 1), ENNReal.ofReal (B * a n ^ 20) := ENNReal.tsum_le_tsum hE
      _ = ENNReal.ofReal ((Fintype.card (J n × J (n + 1)) : ℝ) * (B * a n ^ 20)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hNum
  have haT : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have haS : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hPow (n j : ℕ) : a n ^ j = (((1 : ℝ) / 2) ^ j) ^ n := by
    dsimp [a]
    rw [← pow_mul, mul_comm n j, pow_mul]
  refine exists_continuous_joint_version_of_approximants P (Y := Y) hY haT ?_
    (fun n ↦ (ha n).le) haS ?_
  · intro x
    refine ((ENNReal.tsum_le_tsum (hErr x)).trans_lt ?_).ne
    simp_rw [hPow _ 2]
    exact summable_geometric_ofReal_lt_top (by positivity) (by norm_num) (by norm_num)
  · refine ((ENNReal.tsum_le_tsum hStep).trans_lt ?_).ne
    simp_rw [hPow _ 4]
    exact summable_geometric_ofReal_lt_top (show 0 ≤ 256 * B from mul_nonneg (by norm_num) hB)
      (by norm_num) (by norm_num)

end WhiteNoise

end PAM4D
