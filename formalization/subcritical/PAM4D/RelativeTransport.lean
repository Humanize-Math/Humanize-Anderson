import PAM4D.RelativeHeatDifference
import Mathlib.Topology.Order.Compact

/-!
# Weighted transport of a complementary relative profile

Small spatial shifts use the centered heat-kernel difference. Large
shifts and nearby scales use the ordinary heat moment estimate.
-/

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

private abbrev Rel := Fin n → PAMTorus L

private def relDiam (z : Rel (n := n) (L := L)) : ℝ := uvVertexDiameter (Fin.cons 0 z)

omit [Fact (0 < L)] in
private theorem relDiam_nonneg (z : Rel (n := n) (L := L)) : 0 ≤ relDiam z :=
  uvVertexDiameter_nonneg _

omit [Fact (0 < L)] in
private theorem pair_le_relDiam (z : Rel (n := n) (L := L)) (a b : Fin (n + 1)) :
    dist ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) a) ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) b) ≤
      relDiam z :=
  Finset.le_sup'
    (fun p : Fin (n + 1) × Fin (n + 1) ↦
      dist ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) p.1) ((Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) p.2))
    (Finset.mem_univ (a, b))

omit [Fact (0 < L)] in
private theorem norm_le_relDiam (z : Rel (n := n) (L := L)) (j : Fin n) : ‖z j‖ ≤ relDiam z := by
  simpa only [Fin.cons_succ, Fin.cons_zero, dist_zero_right] using pair_le_relDiam z j.succ 0

omit [Fact (0 < L)] in
private theorem relDiam_add (x y : Rel (n := n) (L := L)) :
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

omit [Fact (0 < L)] in
private theorem relDiam_neg (z : Rel (n := n) (L := L)) : relDiam (-z) = relDiam z := by
  have he : Fin.cons (α := fun _ ↦ PAMTorus L) 0 (-z) = -Fin.cons 0 z := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
  rw [relDiam, relDiam, he, uvVertexDiameter, uvVertexDiameter]
  simp only [Pi.neg_apply, dist_eq_norm, neg_sub_neg, norm_sub_rev]

theorem uvScaledExteriorWeight_add {R : ℝ} (hR : 0 < R) (P : ℕ)
    (x y : Rel (n := n) (L := L)) :
    uvScaledExteriorWeight R P (x + y) ≤ uvScaledExteriorWeight R P x * uvScaledExteriorWeight R P y := by
  change (1 + relDiam (x + y) / R) ^ P ≤ (1 + relDiam x / R) ^ P * (1 + relDiam y / R) ^ P
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith [div_nonneg (relDiam_nonneg (x + y)) hR.le])
  have h := div_le_div_of_nonneg_right (relDiam_add x y) hR.le
  rw [add_div] at h
  nlinarith only [h, mul_nonneg (div_nonneg (relDiam_nonneg x) hR.le)
    (div_nonneg (relDiam_nonneg y) hR.le)]

private theorem exteriorWeight_neg (R : ℝ) (P : ℕ) (z : Rel (n := n) (L := L)) :
    uvScaledExteriorWeight R P (-z) = uvScaledExteriorWeight R P z := by
  change (1 + relDiam (-z) / R) ^ P = (1 + relDiam z / R) ^ P
  rw [relDiam_neg]

theorem uvScaledExteriorWeight_scale_le {r R : ℝ} (hr : 0 < r) (h : r ≤ R) (P : ℕ)
    (z : Rel (n := n) (L := L)) :
    uvScaledExteriorWeight R P z ≤ uvScaledExteriorWeight r P z := by
  have hR := hr.trans_le h
  change (1 + relDiam z / R) ^ P ≤ (1 + relDiam z / r) ^ P
  exact pow_le_pow_left₀ (by linarith [div_nonneg (relDiam_nonneg z) hR.le])
    (add_le_add_left (div_le_div_of_nonneg_left (relDiam_nonneg z) hr h) 1) P

private theorem exteriorWeight_scale_far {r R : ℝ} (hr : 0 < r) (h : r ≤ R) {P : ℕ} (hP : 2 ≤ P)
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

private theorem exteriorWeight_bounded (R : ℝ) (P : ℕ) :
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

private theorem exteriorHeat_translate {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (P : ℕ)
    (z : Rel (n := n) (L := L)) :
    (∫ x, uvScaledExteriorWeight R P x * compactDiagonalProfile4 L t (x - z)) ≤
      uvScaledExteriorWeight R P z *
        ∫ x : Rel (n := n) (L := L), uvScaledExteriorWeight R P x * compactDiagonalProfile4 L t x := by
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let G := compactDiagonalProfile4 (n := n) L t
  have hG := (compactDiagonalProfile4_integrable_mass (n := n) L ht).1
  have hG0 (x : Rel (n := n) (L := L)) : 0 ≤ G x := compactDiagonalProfile4_nonneg L t x
  obtain ⟨B, hB⟩ := exteriorWeight_bounded (n := n) (L := L) R P
  have hI (y : Rel (n := n) (L := L)) : Integrable (fun x ↦ w (x + y) * G x) := by
    refine (hG.const_mul B).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact (((uvScaledExteriorWeight_continuous R P L).measurable.comp
        (measurable_id.add measurable_const)).mul (compactDiagonalProfile4_measurable L t)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg
        (zero_le_one.trans (uvScaledExteriorWeight_one_le hR P _)) (hG0 _))]
      exact mul_le_mul_of_nonneg_right (hB _) (hG0 _)
  have hI₀ : Integrable (fun x ↦ w x * G x) := by
    simpa only [add_zero] using hI 0
  have hp : MeasurePreserving (MeasurableEquiv.addLeft z) :=
    volume_preserving_pi (fun j ↦ measurePreserving_add_left volume (z j))
  have hShift : (∫ x, w x * G (x - z)) = ∫ x, w (x + z) * G x := by
    have h := hp.integral_comp' (fun x ↦ w x * G (x - z))
    change (∫ x, w (z + x) * G (z + x - z)) = ∫ x, w x * G (x - z) at h
    simpa only [add_comm z, add_sub_cancel_right] using h.symm
  change (∫ x, w x * G (x - z)) ≤ w z * ∫ x, w x * G x
  rw [hShift, ← integral_const_mul]
  refine integral_mono (hI z) (hI₀.const_mul _) fun x ↦ ?_
  rw [← mul_assoc, mul_comm (w z)]
  exact mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_add hR P x z) (hG0 x)

private theorem exteriorHeat_difference_coarse {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (P : ℕ)
    (z : Rel (n := n) (L := L)) :
    (∫ x, uvScaledExteriorWeight R P x * ‖(compactDiagonalProfile4 L t (x - z) : ℂ) +
        (compactDiagonalProfile4 L t (x + z) : ℂ) - 2 * (compactDiagonalProfile4 L t x : ℂ)‖) ≤
      4 * uvScaledExteriorWeight R P z *
        ∫ x : Rel (n := n) (L := L), uvScaledExteriorWeight R P x * compactDiagonalProfile4 L t x := by
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let G := compactDiagonalProfile4 (n := n) L t
  let g (x : Rel (n := n) (L := L)) := (G (x - z) : ℂ) + (G (x + z) : ℂ) - 2 * (G x : ℂ)
  have hw (x : Rel (n := n) (L := L)) : 0 ≤ w x :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hR P x)
  have hG0 (x : Rel (n := n) (L := L)) : 0 ≤ G x := compactDiagonalProfile4_nonneg L t x
  obtain ⟨B, hB⟩ := exteriorWeight_bounded (n := n) (L := L) R P
  obtain ⟨K, hK⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hBe (x : Rel (n := n) (L := L)) : ‖G x‖ ≤ K := by
    simpa only [Complex.norm_real] using hK x
  have hi (y : Rel (n := n) (L := L)) : Integrable (fun x ↦ w x * G (x - y)) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound ?_ (B * K) (.of_forall fun x ↦ ?_))
    · exact ((uvScaledExteriorWeight_continuous R P L).measurable.mul
        ((compactDiagonalProfile4_measurable L t).comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (hw _)]
      exact mul_le_mul (hB _) (hBe _) (norm_nonneg _) ((hw 0).trans (hB 0))
  have h₁ := hi z
  have h₂ : Integrable (fun x ↦ w x * G (x + z)) := by simpa only [sub_neg_eq_add] using hi (-z)
  have h₃ : Integrable (fun x ↦ w x * G x) := by simpa only [sub_zero] using hi 0
  have hsum : Integrable (fun x ↦ w x * G (x - z) + w x * G (x + z) + 2 * (w x * G x)) :=
    (h₁.add h₂).add (h₃.const_mul 2)
  have hDom (x : Rel (n := n) (L := L)) :
      w x * ‖g x‖ ≤ w x * G (x - z) + w x * G (x + z) + 2 * (w x * G x) := by
    have h := (norm_sub_le ((G (x - z) : ℂ) + (G (x + z) : ℂ)) (2 * (G x : ℂ))).trans
      (add_le_add_right (norm_add_le _ _) _)
    simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real,
      Real.norm_of_nonneg (hG0 _)] at h
    exact (mul_le_mul_of_nonneg_left h (hw x)).trans_eq (by ring)
  have hMeas : Measurable g := by
    have hp := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable (n := n) L t)
    exact ((hp.comp (measurable_id.sub measurable_const)).add (hp.comp (measurable_id.add measurable_const))).sub
      (measurable_const.mul hp)
  have hIg : Integrable (fun x ↦ w x * ‖g x‖) :=
    hsum.mono' ((uvScaledExteriorWeight_continuous R P L).measurable.mul
      hMeas.norm).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw x) (norm_nonneg _))]
        exact hDom x)
  have hTrans := exteriorHeat_translate hR ht P z
  have hTrans' : (∫ x, w x * G (x + z)) ≤ w z * ∫ x, w x * G x := by
    simpa only [sub_neg_eq_add, exteriorWeight_neg] using exteriorHeat_translate hR ht P (-z)
  have hmass₀ : 0 ≤ ∫ x, w x * G x := integral_nonneg fun x ↦ mul_nonneg (hw x) (hG0 x)
  have hW := uvScaledExteriorWeight_one_le hR P z
  change (∫ x, w x * ‖g x‖) ≤ 4 * w z * ∫ x, w x * G x
  calc
    _ ≤ (∫ x, w x * G (x - z) + w x * G (x + z) + 2 * (w x * G x)) :=
      integral_mono hIg hsum hDom
    _ = (∫ x, w x * G (x - z)) + (∫ x, w x * G (x + z)) + 2 * (∫ x, w x * G x) := by
      simpa only [Pi.add_apply, integral_add h₁ h₂, integral_const_mul] using
        integral_add (h₁.add h₂) (h₃.const_mul 2)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hW hmass₀
      change (∫ x, w x * G (x - z)) ≤ _ at hTrans
      linarith

private theorem exteriorHeat_small_shift {r R t α : ℝ} (hr : 0 < r) (hrR : r ≤ R)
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

/-- Quadratic gain for even, zero-mass profiles under relative heat
transport. For each fixed arity and weight exponent the constant is
uniform in the period and in both radii. -/
theorem compactRelativeSmoothing4_even_zeroMass_quadratic (n : ℕ) {P : ℕ} (hP : 2 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ f : (Fin n → PAMTorus L) → ℂ, Integrable f → Measurable f → (∀ z, f (-z) = f z) →
        (∫ z, f z) = 0 →
        (∫ x, uvScaledExteriorWeight R P x * ‖compactRelativeSmoothing4 L (δ * (R ^ 2 - r ^ 2)) f x‖) ≤
          C * (r / R) ^ 2 * ∫ z, uvScaledExteriorWeight r P z * ‖f z‖ := by
  obtain ⟨B, hB, hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale P
    (show (0 : ℝ) ≤ 4 * δ by positivity)
  let K := B ^ (n + 1)
  let α := 3 * δ / 4
  let A := (16 : ℝ) ^ n * 20 * ((n : ℝ) / α) * Real.exp ((n : ℝ) / α / 2) * K
  let C := A + (16 + 4 * (2 : ℝ) ^ P) * K
  have hα : 0 < α := by dsimp [α]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C / 2, by positivity, ?_⟩
  intro L r R hL hr hrR f hf hfm hEven hMass
  let t := δ * (R ^ 2 - r ^ 2)
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let w' := uvScaledExteriorWeight (n := n) (L := L) r P
  let G := compactDiagonalProfile4 (n := n) L t
  have hR := hr.trans hrR
  have ht : 0 < t := by
    dsimp [t]
    exact mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have htR : t ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hδ.le
  obtain ⟨hI, hBound⟩ := hMoment (n := n) (L := L) hR ht (show 0 < 4 * t by positivity)
    (by linarith) (by linarith)
  have hBase : (∫ x : Rel (n := n) (L := L), w x * G x) ≤ K := by
    obtain ⟨_, hb⟩ := hMoment (n := n) (L := L) hR ht ht (by linarith) (by linarith)
    simpa only [uvWeightedL1, compactMixedDiagonalProfile4_same, Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using hb
  obtain ⟨D, hD⟩ := exteriorWeight_bounded (n := n) (L := L) r P
  obtain ⟨D', hD'⟩ := exteriorWeight_bounded (n := n) (L := L) R P
  have hWeighted : Integrable (fun z ↦ w' z * ‖f z‖) := by
    apply (hf.norm.const_mul D).mono' ((uvScaledExteriorWeight_continuous r P L).measurable.mul
      hfm.norm).aestronglyMeasurable
    exact .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z))
        (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
  have hDiff (z : Rel (n := n) (L := L)) :
      (∫ x, w x * ‖(G (x - z) : ℂ) + (G (x + z) : ℂ) - 2 * (G x : ℂ)‖) ≤
        (C * (r / R) ^ 2) * w' z := by
    have hw (z : Rel (n := n) (L := L)) : 0 ≤ w z :=
      zero_le_one.trans (uvScaledExteriorWeight_one_le hR P z)
    have hw' (z : Rel (n := n) (L := L)) : 0 ≤ w' z :=
      zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
    have hRHS {U : ℝ} (hU : U ≤ C) :
        U * (r / R) ^ 2 * w' z ≤ C * (r / R) ^ 2 * w' z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (sq_nonneg _)) (hw' z)
    have hCoarse := (exteriorHeat_difference_coarse hR ht P z).trans
      (mul_le_mul_of_nonneg_left hBase (mul_nonneg (by norm_num) (hw z)))
    by_cases hnear : R ≤ 2 * r
    · have hRatio : (1 / 2 : ℝ) ≤ r / R := (le_div_iff₀ hR).mpr (by linarith)
      have hSq : (1 / 2 : ℝ) ^ 2 ≤ (r / R) ^ 2 := pow_le_pow_left₀ (by norm_num) hRatio 2
      have hOne : 1 ≤ 4 * (r / R) ^ 2 := by linarith
      calc
        _ ≤ 4 * w z * K := hCoarse
        _ ≤ 4 * w' z * K := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (uvScaledExteriorWeight_scale_le hr hrR.le P z) (by norm_num)) hK
        _ ≤ (16 * K) * (r / R) ^ 2 * w' z := by
          have hh := mul_le_mul_of_nonneg_right hOne (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hw' z)) hK)
          linarith only [hh, show 4 * (r / R) ^ 2 * (4 * w' z * K) = 16 * K * (r / R) ^ 2 * w' z by ring]
        _ ≤ _ := hRHS (by dsimp [C]; nlinarith only [hA, mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) P) hK])
    · by_cases hz : R ≤ relDiam z
      · calc
          _ ≤ 4 * w z * K := hCoarse
          _ ≤ (4 * 2 ^ P * K) * (r / R) ^ 2 * w' z := by
            refine (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (exteriorWeight_scale_far hr hrR.le hP z hz) (by norm_num)) hK).trans_eq ?_
            ring
          _ ≤ _ := hRHS (by dsimp [C]; nlinarith only [hA, hK])
      · have htLower : α * R ^ 2 ≤ t := by
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ r) (show r ≤ R / 2 by
            linarith [lt_of_not_ge hnear]) 2
          dsimp [α, t]
          nlinarith only [mul_le_mul_of_nonneg_left hsq hδ.le]
        apply (exteriorHeat_small_shift hr hrR.le hα ht htLower hP z (le_of_not_ge hz) hK hI hBound).trans
        exact hRHS (le_add_of_nonneg_right (by positivity))
  have h := compactRelativeSmoothing4_even_zeroMass_weighted L ht hf hfm hEven hMass
    (uvScaledExteriorWeight_continuous R P L).measurable
    (fun z ↦ zero_le_one.trans (uvScaledExteriorWeight_one_le hR P z)) hD' hWeighted hDiff
  exact h.trans_eq (by dsimp [w']; ring)

end PAM4D
