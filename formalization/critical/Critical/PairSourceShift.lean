import PAM4D.RelativeTransport

/-! Auxiliary estimates adapted from PAM4D.RelativeTransport for an
individual shift, with the comparison radius independent of heat time. -/
noncomputable section
namespace Critical.RelativeHeat
open Filter MeasureTheory Set PAM4D
open scoped BigOperators
set_option maxHeartbeats 850000

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]
abbrev Rel := Fin n → PAMTorus L

def relDiam (z : Rel (n := n) (L := L)) : ℝ := uvVertexDiameter (Fin.cons 0 z)

omit [Fact (0 < L)] in
theorem relDiam_nonneg (z : Rel (n := n) (L := L)) : 0 ≤ relDiam z :=
  uvVertexDiameter_nonneg _

omit [Fact (0 < L)] in
theorem pair_le_relDiam (z : Rel (n := n) (L := L)) (a b : Fin (n + 1)) :
    dist ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) a) ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) b) ≤
      relDiam z :=
  Finset.le_sup'
    (fun p : Fin (n + 1) × Fin (n + 1) ↦
      dist ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) p.1) ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) p.2))
    (Finset.mem_univ (a, b))

omit [Fact (0 < L)] in
theorem norm_le_relDiam (z : Rel (n := n) (L := L)) (j : Fin n) : ‖z j‖ ≤ relDiam z := by
  simpa only [Fin.cons_succ, Fin.cons_zero, dist_zero_right] using pair_le_relDiam z j.succ 0

omit [Fact (0 < L)] in
theorem relDiam_add (x y : Rel (n := n) (L := L)) :
    relDiam (x + y) ≤ relDiam x + relDiam y := by
  have he : Fin.cons (α := fun _ ↦ PAMTorus L) 0 (x + y) = Fin.cons 0 x + Fin.cons 0 y := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
  rw [relDiam, he]
  apply Finset.sup'_le
  intro p _
  let a := (Fin.cons (α := fun _ ↦ PAMTorus L) 0 x) p.1
  let b := (Fin.cons (α := fun _ ↦ PAMTorus L) 0 x) p.2
  let c := (Fin.cons (α := fun _ ↦ PAMTorus L) 0 y) p.1
  let d := (Fin.cons (α := fun _ ↦ PAMTorus L) 0 y) p.2
  change dist (a + c) (b + d) ≤ _
  have hdist : dist (a + c) (b + d) ≤ dist a b + dist c d := by
    simp only [dist_eq_norm]
    rw [show (a + c) - (b + d) = (a - b) + (c - d) by abel]
    exact norm_add_le _ _
  exact hdist.trans (add_le_add (pair_le_relDiam x p.1 p.2) (pair_le_relDiam y p.1 p.2))


theorem exteriorWeight_scale_far {r R : ℝ} (hr : 0 < r) (h : r ≤ R) {P : ℕ} (hP : 2 ≤ P)
    (z : Rel (n := n) (L := L)) (hz : R ≤ relDiam z) :
    uvScaledExteriorWeight R P z ≤ 2 ^ P * (r / R) ^ 2 * uvScaledExteriorWeight r P z := by
  have hR := hr.trans_le h
  let d := relDiam z
  have hRatio : r / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using h)
  have hLe : 1 + d / R ≤ 2 * (r / R) * (1 + d / r) := by
    have hDR : 1 ≤ d / R := (le_div_iff₀ hR).mpr (by simpa using hz)
    have he : 2 * (r / R) * (1 + d / r) = 2 * (r / R + d / R) := by
      field_simp [hr.ne', hR.ne']
      ring
    rw [he]
    linarith [div_nonneg hr.le hR.le]
  change (1 + d / R) ^ P ≤ 2 ^ P * (r / R) ^ 2 * (1 + d / r) ^ P
  calc
    _ ≤ (2 * (r / R) * (1 + d / r)) ^ P :=
      pow_le_pow_left₀ (by linarith [div_nonneg (relDiam_nonneg z) hR.le]) hLe P
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      have hpow : (r / R) ^ P ≤ (r / R) ^ 2 :=
        pow_le_pow_of_le_one (div_nonneg hr.le hR.le) hRatio hP
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (pow_nonneg (by linarith [div_nonneg (relDiam_nonneg z) hr.le]) _)

private theorem relDiam_sq_le_weight {r : ℝ} (hr : 0 < r) {P : ℕ} (hP : 2 ≤ P)
    (z : Rel (n := n) (L := L)) :
    (relDiam z / r) ^ 2 ≤ uvScaledExteriorWeight r P z := by
  let d := relDiam z / r
  have hd : 0 ≤ d := div_nonneg (relDiam_nonneg z) hr.le
  change d ^ 2 ≤ (1 + d) ^ P
  exact (pow_le_pow_left₀ hd (by linarith : d ≤ 1 + d) 2).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + d) hP)

theorem exteriorWeight_bounded (R : ℝ) (P : ℕ) :
    ∃ B : ℝ, ∀ x : Rel (n := n) (L := L), uvScaledExteriorWeight R P x ≤ B := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Rel (n := n) (L := L)))
    (uvScaledExteriorWeight_continuous (n := n) R P L).continuousOn
  exact ⟨uvScaledExteriorWeight R P x, fun z ↦ hx (Set.mem_univ z)⟩

private theorem squareSum_shortLift {z : Rel (n := n) (L := L)} :
    ∃ y : Fin n → Coordinates 4, (∀ j, torusProjection4 L (y j) = z j) ∧
      (∑ j, squareSum (y j)) ≤ 4 * (n : ℝ) * relDiam z ^ 2 := by
  choose y hy hnorm using fun j : Fin n ↦ exists_torusLift_norm_le L (z j)
  refine ⟨y, hy, ?_⟩
  have h (j : Fin n) : squareSum (y j) ≤ 4 * relDiam z ^ 2 := by
    unfold squareSum
    calc
      _ ≤ ∑ _ : Fin 4, relDiam z ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (y j) i).trans
          ((hnorm j).trans (norm_le_relDiam z j))) 2
      _ = _ := by norm_num
  calc
    _ ≤ ∑ _ : Fin n, 4 * relDiam z ^ 2 := Finset.sum_le_sum fun j _ ↦ h j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


theorem exteriorHeat_small_shift {r R t α : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hα : 0 < α) (ht : 0 < t) (htR : α * R ^ 2 ≤ t) {P : ℕ} (hP : 2 ≤ P)
    (z : Rel (n := n) (L := L)) (hz : relDiam z ≤ R) {K : ℝ} (hK : 0 ≤ K)
    (hI : Integrable (fun x : Rel (n := n) (L := L) ↦
      uvScaledExteriorWeight R P x * ‖(compactMixedDiagonalProfile4 L t (4 * t) x : ℂ)‖))
    (hMoment : (∫ x : Rel (n := n) (L := L), uvScaledExteriorWeight R P x *
      ‖(compactMixedDiagonalProfile4 L t (4 * t) x : ℂ)‖) ≤ K) :
    (∫ x, uvScaledExteriorWeight R P x * ‖(compactDiagonalProfile4 L t (x - z) : ℂ) +
        (compactDiagonalProfile4 L t (x + z) : ℂ) - 2 * (compactDiagonalProfile4 L t x : ℂ)‖) ≤
      ((16 : ℝ) ^ n * 20 * ((n : ℝ) / α) * Real.exp ((n : ℝ) / α / 2) * K) *
        (r / R) ^ 2 * uvScaledExteriorWeight r P z := by
  have hR := hr.trans_le hrR
  obtain ⟨y, hy, hY⟩ := squareSum_shortLift (n := n) (L := L) (z := z)
  let d := relDiam z
  let b := (1 / (4 * t)) * ∑ j, squareSum (y j)
  let c := (16 : ℝ) ^ n * (20 * b * Real.exp (b / 2))
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let w' := uvScaledExteriorWeight (n := n) (L := L) r P
  let G := compactDiagonalProfile4 (n := n) L t
  let g (x : Rel (n := n) (L := L)) := (G (x - z) : ℂ) + (G (x + z) : ℂ) - 2 * (G x : ℂ)
  let J (x : Rel (n := n) (L := L)) := ‖(compactMixedDiagonalProfile4 L t (4 * t) x : ℂ)‖
  have hd : 0 ≤ d := relDiam_nonneg z
  have hN : 0 ≤ (n : ℝ) / α := by positivity
  have hb : 0 ≤ b := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ squareSum_nonneg _)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hCalc : b ≤ ((n : ℝ) / α) * (d / R) ^ 2 := by
    change (1 / (4 * t)) * (∑ j, squareSum (y j)) ≤ _
    have htime : 1 / (4 * t) ≤ 1 / (4 * (α * R ^ 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (mul_le_mul htime hY (Finset.sum_nonneg fun j _ ↦ squareSum_nonneg _) (by positivity)).trans_eq ?_
    change 1 / (4 * (α * R ^ 2)) * (4 * (n : ℝ) * d ^ 2) = _
    field_simp [hα.ne', hR.ne']
    ring
  have hRatio : (d / R) ^ 2 ≤ 1 := by
    have h : d / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hz)
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hd hR.le) h 2
  have hLog : Real.exp (b / 2) ≤ Real.exp ((n : ℝ) / α / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [hCalc.trans (mul_le_of_le_one_right hN hRatio)]
  have hSmall : (d / R) ^ 2 ≤ (r / R) ^ 2 * w' z := by
    have heq : (d / R) ^ 2 = (r / R) ^ 2 * (d / r) ^ 2 := by
      field_simp [hr.ne', hR.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (relDiam_sq_le_weight hr hP z) (sq_nonneg _)
  have hPoint (x : Rel (n := n) (L := L)) : ‖g x‖ ≤ c * J x := by
    have ha := compactDiagonalProfile4_secondDifference ht x y
    dsimp only at ha
    simp only [hy] at ha
    have hAbs : ‖g x‖ = |G (x - z) + G (x + z) - 2 * G x| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [hAbs, show J x = compactMixedDiagonalProfile4 L t (4 * t) x from
      (Complex.norm_real _).trans (Real.norm_of_nonneg (compactMixedDiagonalProfile4_nonneg L t _ _))]
    convert ha using 1
    dsimp [c, b]
    ring
  have hMeas : Measurable g := by
    have hp := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable (n := n) L t)
    exact ((hp.comp (measurable_id.sub measurable_const)).add (hp.comp (measurable_id.add measurable_const))).sub
      (measurable_const.mul hp)
  have hw (x : Rel (n := n) (L := L)) : 0 ≤ w x :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hR P x)
  have hDominates (x : Rel (n := n) (L := L)) : w x * ‖g x‖ ≤ c * (w x * J x) :=
    (mul_le_mul_of_nonneg_left (hPoint x) (hw x)).trans_eq (by ring)
  have hI' : Integrable (fun x ↦ c * (w x * J x)) := hI.const_mul c
  have hi : Integrable (fun x ↦ w x * ‖g x‖) := hI'.mono'
    ((uvScaledExteriorWeight_continuous R P L).measurable.mul hMeas.norm).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw x) (norm_nonneg _))]
      exact hDominates x)
  change (∫ x, w x * ‖g x‖) ≤ _
  calc
    _ ≤ (∫ x, c * (w x * J x)) := integral_mono hi hI' hDominates
    _ = c * ∫ x, w x * J x := integral_const_mul _ _
    _ ≤ c * K := mul_le_mul_of_nonneg_left hMoment hc
    _ ≤ _ := by
      have h := mul_le_mul (hCalc.trans (mul_le_mul_of_nonneg_left hSmall hN)) hLog
        (Real.exp_pos _).le (mul_nonneg hN (mul_nonneg (sq_nonneg _)
          (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z))))
      calc
        c * K = (16 ^ n * 20) * (b * Real.exp (b / 2)) * K := by dsimp [c]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hK).trans_eq
          (by dsimp only [w']; ring)

end Critical.RelativeHeat
