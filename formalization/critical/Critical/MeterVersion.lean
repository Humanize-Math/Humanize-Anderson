import Critical.RollingNet

/-! Gaussian interpolation for the two-scale divided difference on the
four-torus. Two consecutive six-dimensional nets cost 4096² points
per step. The twenty-eighth moment leaves a summable fourth power. -/
open Filter MeasureTheory PAM4D
open scoped ENNReal Topology
noncomputable section
namespace Critical.Shield.RollingNoise.Six

variable {T Ω : Type*} [PseudoMetricSpace T] [CompactSpace T]
  [MeasurableSpace T] [OpensMeasurableSpace T] [MeasurableSpace Ω]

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

theorem interpolate (W : WhiteNoiseLaw ρ P)
    {test : T → Lp ℝ 2 ρ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hLip : ∀ x y, ‖test x - test y‖ ≤ A * dist x y)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (p : (n : ℕ) → J n → T)
    (hNet : ∀ n x, ∃ i, dist x (p n i) < R * ((1 : ℝ) / 4) ^ n)
    (hCard : ∀ n, Fintype.card (J n) ≤ 4096 ^ n) :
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
  let B := (uvPairingCount 14 : ℝ) * (2 * A * R) ^ 28
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hNear (n : ℕ) (i : J n) (j : J (n + 1))
      (hij : dist (p n i) (p (n + 1) j) < r n + r (n + 1)) :
      P {ω | a n < |W.evaluate (test (p n i)) ω - W.evaluate (test (p (n + 1) j)) ω|} ≤
        ENNReal.ofReal (B * a n ^ 28) := by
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
    have hI := W.increment_even_abs f g 14
    have hm : Measurable (fun ω ↦ W.evaluate f ω - W.evaluate g ω) :=
      (W.measurable_evaluate f).sub (W.measurable_evaluate g)
    refine measure_abs_tail_pow P hm (ha n) (by positivity) hI.1 ?_
    rw [hI.2]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfg 28)
      (by positivity : 0 ≤ (uvPairingCount 14 : ℝ))
    exact h.trans_eq (by dsimp only [B]; ring)
  have hStep (n : ℕ) : P {ω | a n < dist (Y n ω) (Y (n + 1) ω)} ≤
      ENNReal.ofReal (4096 * B * a n ^ 4) := by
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
    have hE (ij : J n × J (n + 1)) : P (E ij) ≤ ENNReal.ofReal (B * a n ^ 28) := by
      by_cases h : dist (p n ij.1) (p (n + 1) ij.2) < r n + r (n + 1)
      · exact (measure_mono (fun _ hw ↦ hw.2)).trans (hNear n ij.1 ij.2 h)
      · simp [E, h]
    have hNum : (Fintype.card (J n × J (n + 1)) : ℝ) * (B * a n ^ 28) ≤ 4096 * B * a n ^ 4 := by
      have hCard' : Fintype.card (J n × J (n + 1)) ≤ 4096 ^ n * 4096 ^ (n + 1) := by
        rw [Fintype.card_prod]
        exact Nat.mul_le_mul (hCard n) (hCard (n + 1))
      have hCast : (Fintype.card (J n × J (n + 1)) : ℝ) ≤ (4096 : ℝ) ^ n * 4096 ^ (n + 1) := by
        exact_mod_cast hCard'
      refine (mul_le_mul_of_nonneg_right hCast (by positivity)).trans_eq ?_
      have hA2 : (4096 : ℝ) ^ n * a n ^ 12 = 1 := by
        dsimp [a]
        rw [← pow_mul, mul_comm n 12, pow_mul, ← mul_pow]
        norm_num
      calc
        _ = 4096 * B * a n ^ 4 * ((4096 ^ n * a n ^ 12) * (4096 ^ n * a n ^ 12)) := by
          rw [pow_succ (4096 : ℝ) n]
          ring
        _ = _ := by rw [hA2, one_mul, mul_one]
    calc
      _ ≤ ∑' ij, P (E ij) := (measure_mono hSub).trans (measure_iUnion_le E)
      _ ≤ ∑' _ : J n × J (n + 1), ENNReal.ofReal (B * a n ^ 28) := ENNReal.tsum_le_tsum hE
      _ = ENNReal.ofReal ((Fintype.card (J n × J (n + 1)) : ℝ) * (B * a n ^ 28)) := by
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
    exact summable_geometric_ofReal_lt_top (show 0 ≤ 4096 * B from mul_nonneg (by norm_num) hB)
      (by norm_num) (by norm_num)

end WhiteNoise


abbrev Index (n : ℕ) := Fin (4^n) × (Fin (4^n) × (Fin 4 → Fin (4^n)))

variable {a : ℝ}

def grid (ha : a ≤ 1) (n : ℕ) (i : Index n) : Range a × Domain a :=
  ((point ha n (i.1,i.2.2)).1,point ha n i.2)

theorem cover₂ (hp : 0 < a) (ha : a ≤ 1) (n : ℕ) (x : Range a × Domain a) :
    ∃ i : Index n, dist x (grid ha n i) < 2 * ((1:ℝ)/4)^n := by
  obtain ⟨i,hi⟩ := cover hp ha n (x.1,x.2.2)
  obtain ⟨j,hj⟩ := cover hp ha n x.2
  rw [Prod.dist_eq] at hi
  exact ⟨(i.1,j),max_lt (max_lt_iff.mp hi).1 hj⟩

theorem size (n : ℕ) : Fintype.card (Index n) ≤ 4096 ^ n := by
  unfold Index
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (card n)).trans_eq (mul_pow 4 1024 n).symm

end Critical.Shield.RollingNoise.Six
