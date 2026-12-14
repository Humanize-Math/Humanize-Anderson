import PAM4D.CompactHeatTail
import PAM4D.MixedDiagonalWeight

/-!
# Diameter moments of independent heat increments

A common threshold bounds the diameter when all increments are short.
In the complementary region, a single maximal increment incurs the
Gaussian tail penalty. Summing over its possible positions yields a
logarithmic dependence on the number of endpoints.
-/

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

private theorem bounded_product_integrable {I : Type*} [Fintype I] (K : I → PAMTorus L → ℝ)
    {B : ℝ} (hM : ∀ i, Measurable (K i)) (hBound : ∀ i x, ‖K i x‖ ≤ B) :
    Integrable (fun z : I → PAMTorus L ↦ ∏ j, K j (z j)) := by
  have hm := Finset.measurable_prod Finset.univ fun j _ ↦ (hM j).comp (measurable_pi_apply j)
  refine memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable (B ^ Fintype.card I)
    (.of_forall fun z ↦ ?_))
  rw [norm_prod]
  simpa only [Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod (s := Finset.univ) (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hBound j (z j))

/-- Omitted end smoothing is implemented by a deterministic zero increment. -/
def flaggedHeatIncrements4 (flag : Fin (n+1) → Bool) (z : Fin (n+1) → PAMTorus L) :
    Fin (n+1) → PAMTorus L := fun i ↦ if flag i then 0 else z i

omit [Fact (0 < L)] in
theorem flaggedHeatIncrements4_continuous (flag : Fin (n+1) → Bool) :
    Continuous (flaggedHeatIncrements4 (L := L) flag) := by
  apply continuous_pi
  intro i
  unfold flaggedHeatIncrements4
  split
  · exact continuous_const
  · exact continuous_apply i

omit [Fact (0 < L)] in
private theorem diameter_le_twice_max (flag : Fin (n+1) → Bool) (z : Fin (n+1) → PAMTorus L) :
    ∃ j : Fin (n + 1), uvVertexDiameter (flaggedHeatIncrements4 flag z) ≤ 2 * dist (z j) 0 ∧
      ∀ i, dist (z i) 0 ≤ dist (z j) 0 := by
  let d (j : Fin (n + 1)) := dist (z j) 0
  let y := flaggedHeatIncrements4 flag z
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty d
  have hmax (i : Fin (n + 1)) : d i ≤ d j := (Finset.le_sup' d (Finset.mem_univ i)).trans_eq hj
  have hy (i : Fin (n+1)) : dist (y i) 0 ≤ d j := by
    unfold y flaggedHeatIncrements4
    split
    · simpa only [dist_self] using (dist_nonneg : 0 ≤ d j)
    · exact hmax i
  refine ⟨j, ?_, hmax⟩
  apply Finset.sup'_le
  intro p _
  have h := dist_triangle (y p.1) 0 (y p.2)
  rw [dist_comm (0 : PAMTorus L) (y p.2)] at h
  exact h.trans ((add_le_add (hy _) (hy _)).trans_eq (by ring))

private def independentHeatDiameterWeight (R : ℝ) (P : ℕ) (z : Fin (n + 1) → PAMTorus L) : ℝ :=
  (1 + uvVertexDiameter z / R) ^ P

omit [Fact (0 < L)] in
private theorem independentHeatDiameterWeight_continuous (R : ℝ) (P : ℕ) :
    Continuous (independentHeatDiameterWeight (n := n) (L := L) R P) := by
  unfold independentHeatDiameterWeight uvVertexDiameter
  apply (continuous_const.add ((?_ : Continuous _).div_const R)).pow
  apply Continuous.finset_sup'_apply
  intro p _
  exact (continuous_apply p.1).dist (continuous_apply p.2)

/-- A threshold estimate for the weighted diameter of independent
periodic heat increments. The Gaussian tail term costs only the number
of possible maximal coordinates, with no exponential loss in arity. -/
theorem compactIndependentHeat4_flagged_diameter_threshold {R t a : ℝ} (hR : 0 < R) (ht : 0 < t)
    (ha : 0 ≤ a) (P : ℕ) (flag : Fin (n+1) → Bool) :
    (∫ z : Fin (n + 1) → PAMTorus L, independentHeatDiameterWeight R P (flaggedHeatIncrements4 flag z) *
      ∏ j, compactTorusHeat4 L t (z j)) ≤
      (1 + 2 * a / R) ^ P + (n + 1 : ℝ) * (4 * Real.exp (-(a ^ 2) / (8 * t))) *
        ∫ x : PAMTorus L, uvScaledRelativeWeight (R / 2) P x * compactTorusHeat4 L (2 * t) x := by
  let I := Fin (n + 1)
  let w := independentHeatDiameterWeight (n := n) (L := L) R P ∘ flaggedHeatIncrements4 flag
  let W := uvScaledRelativeWeight (L := L) (R / 2) P
  let b := (1 + 2 * a / R) ^ P
  let d := 4 * Real.exp (-(a ^ 2) / (8 * t))
  let H := compactTorusHeat4 L t
  let H' (x : PAMTorus L) := W x * compactTorusHeat4 L (2 * t) x
  let F (z : I → PAMTorus L) := ∏ j, H (z j)
  let G (j : I) (z : I → PAMTorus L) := ∏ i, Function.update (fun _ : I ↦ H) j H' i (z i)
  let B (z : I → PAMTorus L) := b * F z + d * ∑ j, G j z
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hH₀ (x : PAMTorus L) : 0 ≤ H x := periodHeat4Real_nonneg _ _ _
  have hW₀ (x : PAMTorus L) : 0 ≤ W x :=
    zero_le_one.trans (uvScaledRelativeWeight_one_le (R := R / 2) (by positivity) P x)
  have hH'₀ (x : PAMTorus L) : 0 ≤ H' x := mul_nonneg (hW₀ x) (periodHeat4Real_nonneg _ _ _)
  have hF₀ (z : I → PAMTorus L) : 0 ≤ F z := Finset.prod_nonneg fun _ _ ↦ hH₀ _
  have hG₀ (j : I) (z : I → PAMTorus L) : 0 ≤ G j z := by
    apply Finset.prod_nonneg
    intro i _
    by_cases h : i = j
    · subst i
      simpa only [Function.update_self] using hH'₀ (z j)
    · simpa only [Function.update_of_ne h] using hH₀ (z i)
  have hDom (z : I → PAMTorus L) : w z * F z ≤ B z := by
    obtain ⟨j, hj, _⟩ := diameter_le_twice_max flag z
    have hW : w z ≤ W (z j) := by
      change (1 + uvVertexDiameter (flaggedHeatIncrements4 flag z) / R) ^ P ≤ (1 + dist (z j) 0 / (R / 2)) ^ P
      apply pow_le_pow_left₀ (by linarith [div_nonneg (uvVertexDiameter_nonneg (flaggedHeatIncrements4 flag z)) hR.le])
      have h := div_le_div_of_nonneg_right hj hR.le
      rw [show dist (z j) 0 / (R / 2) = 2 * dist (z j) 0 / R by ring]
      exact add_le_add_left h 1
    by_cases hShort : dist (z j) 0 ≤ a
    · have hSmall : w z ≤ b := by
        apply hW.trans
        change (1 + dist (z j) 0 / (R / 2)) ^ P ≤ (1 + 2 * a / R) ^ P
        apply pow_le_pow_left₀ (by positivity)
        rw [show dist (z j) 0 / (R / 2) = 2 * dist (z j) 0 / R by ring]
        exact add_le_add_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hShort (by norm_num)) hR.le) 1
      exact (mul_le_mul_of_nonneg_right hSmall (hF₀ z)).trans
        (le_add_of_nonneg_right (mul_nonneg hd (Finset.sum_nonneg fun j _ ↦ hG₀ j z)))
    · have hTail : H (z j) ≤ d * compactTorusHeat4 L (2 * t) (z j) :=
        compactTorusHeat4_tail_density ht ha (le_of_not_ge hShort)
      have hProduct : w z * F z ≤ d * G j z := by
        have Hcut : G j z = H' (z j) * ∏ i ∈ Finset.univ.erase j, H (z i) := by
          change (∏ i, Function.update (fun _ : I ↦ H) j H' i (z i)) = _
          have hEq (i : I) : Function.update (fun _ : I ↦ H) j H' i (z i) =
              Function.update (fun i ↦ H (z i)) j (H' (z j)) i := by
            by_cases h : i = j
            · subst i
              rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne h, Function.update_of_ne h]
          simp_rw [hEq]
          rw [Finset.prod_update_of_mem (Finset.mem_univ j), ← Finset.erase_eq]
        change w z * (∏ i, H (z i)) ≤ d * G j z
        rw [Hcut, ← Finset.mul_prod_erase Finset.univ (fun i ↦ H (z i)) (Finset.mem_univ j)]
        change w z * (H (z j) * ∏ i ∈ Finset.univ.erase j, H (z i)) ≤
          d * (H' (z j) * ∏ i ∈ Finset.univ.erase j, H (z i))
        rw [← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ hH₀ (z i))
        exact (mul_le_mul hW hTail (hH₀ _) (hW₀ _)).trans_eq (by dsimp [H']; ring)
      exact hProduct.trans ((mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ hG₀ i z) (Finset.mem_univ j)) hd).trans
        (le_add_of_nonneg_left (mul_nonneg hb (hF₀ z))))
  have hH : Measurable H := compactTorusHeat4_measurable L t
  have hH' : Measurable H' := (uvScaledRelativeWeight_continuous (R / 2) P L).measurable.mul
    (compactTorusHeat4_measurable L (2 * t))
  obtain ⟨c, _, hc⟩ := periodHeat4Real_uniform
  obtain ⟨bW, hbW⟩ := (isCompact_range (uvScaledRelativeWeight_continuous (R / 2) P L)).bddAbove
  let c₁ := c * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  let c₂ := bW * (c * ((2 * t)⁻¹ ^ 2 + L⁻¹ ^ 4))
  let c₀ := max c₁ c₂
  have h₁ (x : PAMTorus L) : ‖H x‖ ≤ c₀ := by
    rw [Real.norm_of_nonneg (hH₀ x)]
    exact (hc (show 0 < L from Fact.out) ht _).trans (le_max_left _ _)
  have h₂ (x : PAMTorus L) : ‖H' x‖ ≤ c₀ := by
    rw [Real.norm_of_nonneg (hH'₀ x)]
    exact (mul_le_mul (hbW (mem_range_self x)) (hc (show 0 < L from Fact.out) (by positivity) _)
      (periodHeat4Real_nonneg _ _ _) ((hW₀ x).trans (hbW (mem_range_self x)))).trans (le_max_right _ _)
  have hFI : Integrable F := bounded_product_integrable (fun _ ↦ H) (fun _ ↦ hH) (fun _ ↦ h₁)
  have hGI (j : I) : Integrable (G j) := by
    change Integrable (fun z : I → PAMTorus L ↦ ∏ i, Function.update (fun _ : I ↦ H) j H' i (z i))
    apply bounded_product_integrable
    · intro i
      by_cases h : i = j
      · subst i; simpa only [Function.update_self] using hH'
      · simpa only [Function.update_of_ne h] using hH
    · intro i x
      by_cases h : i = j
      · subst i; simpa only [Function.update_self] using h₂ x
      · simpa only [Function.update_of_ne h] using h₁ x
  have hGSum : Integrable (fun z ↦ ∑ j, G j z) :=
    integrable_finset_sum _ (fun j _ ↦ hGI j)
  have hBI : Integrable B := (hFI.const_mul b).add (hGSum.const_mul d)
  have hWI : Integrable (fun z ↦ w z * F z) := by
    apply hBI.mono' (((independentHeatDiameterWeight_continuous R P).comp (flaggedHeatIncrements4_continuous flag)).measurable.aestronglyMeasurable.mul
      hFI.aestronglyMeasurable)
    exact .of_forall fun z ↦ by
      change ‖w z * F z‖ ≤ B z
      rw [Real.norm_of_nonneg (mul_nonneg
        (show 0 ≤ w z from pow_nonneg (by linarith [div_nonneg (uvVertexDiameter_nonneg (flaggedHeatIncrements4 flag z)) hR.le]) P)
        (hF₀ z))]
      exact hDom z
  have hFMass : (∫ z, F z) = 1 := by
    change (∫ z : I → PAMTorus L, ∏ i, H (z i)) = _
    rw [integral_fintype_prod_eq_prod I (fun _ ↦ H)]
    simp only [H, compactTorusHeat4_mass L ht, Finset.prod_const_one]
  have hGMass (j : I) : (∫ z, G j z) = ∫ x, H' x := by
    change (∫ z : I → PAMTorus L, ∏ i, Function.update (fun _ : I ↦ H) j H' i (z i)) = _
    rw [integral_fintype_prod_eq_prod I (Function.update (fun _ : I ↦ H) j H')]
    have hEq (i : I) : (∫ x, Function.update (fun _ : I ↦ H) j H' i x) =
        Function.update (fun _ : I ↦ (1 : ℝ)) j (∫ x, H' x) i := by
      by_cases h : i = j
      · subst i; simp only [Function.update_self]
      · simp only [Function.update_of_ne h, H, compactTorusHeat4_mass L ht]
    simp_rw [hEq]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const_one, mul_one]
  change (∫ z, w z * F z) ≤ b + (n + 1 : ℝ) * d * ∫ x, H' x
  refine (integral_mono hWI hBI hDom).trans_eq ?_
  have hBI' : (∫ z, B z) = b * (∫ z, F z) + d * (∫ z, ∑ j, G j z) := by
    simpa only [B, Pi.add_apply, integral_const_mul] using integral_add (hFI.const_mul b) (hGSum.const_mul d)
  rw [hBI', hFMass, mul_one]
  have hInt : (∫ z, ∑ j, G j z) = ∑ j, ∫ z, G j z := integral_finset_sum _ (fun j _ ↦ hGI j)
  rw [hInt]
  simp only [hGMass, Finset.sum_const, Finset.card_univ, show Fintype.card I = n + 1 from Fintype.card_fin _,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem compactIndependentHeat4_diameter_threshold {R t a : ℝ} (hR : 0 < R) (ht : 0 < t)
    (ha : 0 ≤ a) (P : ℕ) :
    (∫ z : Fin (n + 1) → PAMTorus L, independentHeatDiameterWeight R P z *
      ∏ j, compactTorusHeat4 L t (z j)) ≤
      (1 + 2 * a / R) ^ P + (n + 1 : ℝ) * (4 * Real.exp (-(a ^ 2) / (8 * t))) *
        ∫ x : PAMTorus L, uvScaledRelativeWeight (R / 2) P x * compactTorusHeat4 L (2 * t) x := by
  have h (z : Fin (n+1) → PAMTorus L) : flaggedHeatIncrements4 (fun _ ↦ false) z = z := by
    funext j; rfl
  simpa only [h] using compactIndependentHeat4_flagged_diameter_threshold (n := n) (L := L) hR ht ha P (fun _ ↦ false)

set_option maxHeartbeats 600000 in
/-- Relative profile moments are exactly the diameter moments of the
independent endpoint increments, after translating by the anchor. -/
theorem compactDiagonalProfile4_diameter_moment_eq {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (P : ℕ) :
    (∫ z : Fin n → PAMTorus L, uvScaledExteriorWeight R P z * compactDiagonalProfile4 L t z) =
      ∫ x : Fin (n + 1) → PAMTorus L, independentHeatDiameterWeight R P x *
        ∏ j, compactTorusHeat4 L t (x j) := by
  let Z := Fin n → PAMTorus L
  let Y := Fin (n + 1) → PAMTorus L
  let p := compactTorusHeat4 L t
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let W := independentHeatDiameterWeight (n := n) (L := L) R P
  let J (x : Y) := W x * ∏ j, p (x j)
  let F (a : PAMTorus L) (z : Z) := w z * (p a * ∏ j, p (z j - a))
  have hP₀ (x : PAMTorus L) : 0 ≤ p x := periodHeat4Real_nonneg _ _ _
  have hw₀ (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hR P z)
  have hW₀ (z : Y) : 0 ≤ W z := pow_nonneg (by
    change 0 ≤ 1 + uvVertexDiameter z / R
    linarith [div_nonneg (uvVertexDiameter_nonneg z) hR.le]) P
  have hp := compactTorusHeat4_measurable L t
  have hFMeas : Measurable (fun az : PAMTorus L × Z ↦ F az.1 az.2) := by
    exact ((uvScaledExteriorWeight_continuous R P L).measurable.comp measurable_snd).mul
      ((hp.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
        hp.comp (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst)))
  have hJMeas : Measurable J := (independentHeatDiameterWeight_continuous R P).measurable.mul
    (Finset.measurable_prod _ fun j _ ↦ hp.comp (measurable_pi_apply j))
  obtain ⟨B, hB⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := n) R P L)).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_range (independentHeatDiameterWeight_continuous (n := n) (L := L) R P)).bddAbove
  obtain ⟨C, hC, hPC⟩ := periodHeat4Real_uniform
  let A := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP_le (x : PAMTorus L) : p x ≤ A := hPC (show 0 < L from Fact.out) ht _
  have hFI : Integrable (fun az : PAMTorus L × Z ↦ F az.1 az.2) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hFMeas.aestronglyMeasurable (B * (A * A ^ n))
      (.of_forall fun az ↦ ?_))
    have hProd := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (fun j _ ↦ hP₀ (az.2 j - az.1)) (fun j _ ↦ hP_le (az.2 j - az.1))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
    rw [Real.norm_of_nonneg (show 0 ≤ F az.1 az.2 from mul_nonneg (hw₀ _)
      (mul_nonneg (hP₀ _) (Finset.prod_nonneg fun j _ ↦ hP₀ _)))]
    exact mul_le_mul (hB (mem_range_self az.2))
      (mul_le_mul (hP_le _) hProd (Finset.prod_nonneg fun j _ ↦ hP₀ _) hA)
      (mul_nonneg (hP₀ _) (Finset.prod_nonneg fun j _ ↦ hP₀ _)) ((hw₀ _).trans (hB (mem_range_self az.2)))
  have hJI : Integrable J := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hJMeas.aestronglyMeasurable (D * A ^ (n + 1))
      (.of_forall fun x ↦ ?_))
    have hProd := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun j _ ↦ hP₀ (x j)) (fun j _ ↦ hP_le (x j))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
    rw [Real.norm_of_nonneg (show 0 ≤ J x from mul_nonneg (hW₀ _)
      (Finset.prod_nonneg fun j _ ↦ hP₀ _))]
    exact mul_le_mul (hD (mem_range_self x)) hProd (Finset.prod_nonneg fun j _ ↦ hP₀ _)
      ((hW₀ _).trans (hD (mem_range_self x)))
  have hShift (a : PAMTorus L) : (∫ z, F a z) = ∫ x : Z, J (Fin.cons (-a) x) := by
    let b : Z := fun _ ↦ a
    have hMove : MeasurePreserving (MeasurableEquiv.addLeft b) :=
      volume_preserving_pi fun j ↦ measurePreserving_add_left volume (b j)
    rw [← hMove.integral_comp' (F a)]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    have hCons : Fin.cons (α := fun _ ↦ PAMTorus L) 0 (b + x) =
        (fun _ : Fin (n + 1) ↦ a) + Fin.cons (-a) x := by
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · rfl
    have hDiam : uvVertexDiameter (Fin.cons (α := fun _ ↦ PAMTorus L) 0 (b + x)) =
        uvVertexDiameter (Fin.cons (-a) x) := by
      rw [hCons]
      simp only [uvVertexDiameter, Pi.add_apply, dist_eq_norm, add_sub_add_left_eq_sub]
    have hWeight : w (b + x) = W (Fin.cons (-a) x) := by
      change (1 + uvVertexDiameter (Fin.cons (α := fun _ ↦ PAMTorus L) 0 (b + x)) / R) ^ P =
        (1 + uvVertexDiameter (Fin.cons (α := fun _ ↦ PAMTorus L) (-a) x) / R) ^ P
      rw [hDiam]
    have hCoords : (∏ j : Fin n, p ((b + x) j - a)) = ∏ j : Fin n, p (x j) := by
      apply Finset.prod_congr rfl
      intro j _
      change p (a + x j - a) = p (x j)
      rw [add_sub_cancel_left]
    have hDensity : (∏ j : Fin (n + 1), p (Fin.cons (α := fun _ ↦ PAMTorus L) (-a) x j)) =
        p a * ∏ j : Fin n, p (x j) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, p, compactTorusHeat4_even]
    change w (b + x) * (p a * ∏ j, p ((b + x) j - a)) =
      W (Fin.cons (α := fun _ ↦ PAMTorus L) (-a) x) * ∏ j, p (Fin.cons (α := fun _ ↦ PAMTorus L) (-a) x j)
    rw [hWeight, hCoords, hDensity]
  have hNeg : MeasurePreserving (fun a : PAMTorus L ↦ -a) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))
  let e : (PAMTorus L × Z) ≃ᵐ Y :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ PAMTorus L) (0 : Fin (n + 1))).symm
  have hE (az : PAMTorus L × Z) : e az = Fin.cons az.1 az.2 := by
    change @Fin.insertNth n (fun _ ↦ PAMTorus L) 0 az.1 az.2 = _
    exact Fin.insertNth_zero' az.1 az.2
  have hEP : MeasurePreserving e ((volume : Measure (PAMTorus L)).prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ ↦ (volume : Measure (PAMTorus L))) (0 : Fin (n + 1))).symm
  have hMF : Measurable (fun a : PAMTorus L ↦ ∫ z : Z, J (Fin.cons a z)) := by
    have hh : Measurable (fun az : PAMTorus L × Z ↦ J (e az)) := hJMeas.comp e.measurable
    simp_rw [hE] at hh
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hRemove : (∫ a : PAMTorus L, ∫ z : Z, J (Fin.cons (-a) z)) =
      ∫ a : PAMTorus L, ∫ z : Z, J (Fin.cons a z) := by
    have hh : AEStronglyMeasurable (fun a : PAMTorus L ↦ ∫ z : Z, J (Fin.cons a z))
        ((volume : Measure (PAMTorus L)).map fun a ↦ -a) := hNeg.map_eq.symm ▸ hMF.aestronglyMeasurable
    have he := integral_map hNeg.measurable.aemeasurable hh
    rwa [hNeg.map_eq, eq_comm] at he
  calc
    _ = ∫ z : Z, ∫ a : PAMTorus L, F a z := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ (integral_const_mul (μ := (volume : Measure (PAMTorus L))) (w z)
        (fun a ↦ p a * ∏ j, p (z j - a))).symm
    _ = ∫ a : PAMTorus L, ∫ z : Z, F a z := (integral_integral_swap hFI).symm
    _ = ∫ a : PAMTorus L, ∫ x : Z, J (Fin.cons (-a) x) := by simp only [hShift]
    _ = ∫ a : PAMTorus L, ∫ x : Z, J (Fin.cons a x) := hRemove
    _ = ∫ az : PAMTorus L × Z, J (e az) := by
      have hI : Integrable (fun az ↦ J (e az)) ((volume : Measure (PAMTorus L)).prod volume) :=
        (hEP.integrable_comp hJI.aestronglyMeasurable).mpr hJI
      simpa only [hE] using (integral_prod _ hI).symm
    _ = ∫ x : Y, J x := hEP.integral_comp' J

/-- The spatial weight of the relative heat law has a logarithmic
moment factor in the number of endpoints, with a constant uniform
in the arity, heat time, radius and period. -/
theorem compactIndependentHeat4_flagged_diameter_moment_log (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {L R t : ℝ} [Fact (0 < L)], 0 < R → 0 < t →
      ∀ flag : Fin (n+1) → Bool,
      (∫ z : Fin (n+1) → PAMTorus L, (1+uvVertexDiameter (flaggedHeatIncrements4 flag z)/R)^P *
        ∏ j, compactTorusHeat4 L t (z j)) ≤
        C * (1 + Real.sqrt (t * Real.log (n + 2 : ℝ)) / R) ^ P := by
  obtain ⟨K, hK, hSingle⟩ := compactTorusHeat4_scaled_weighted P
  let c₁ := 2 * Real.sqrt 8
  let c₂ := 2 * Real.sqrt (2 / Real.log 2)
  let C := (1 + c₁) ^ P + 4 * K * (1 + c₂) ^ P
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n L R t hL hR ht flag
  let ℓ := Real.log (n + 2 : ℝ)
  let a := Real.sqrt (8 * t * ℓ)
  let s := Real.sqrt (t * ℓ) / R
  have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hℓ₀ : 0 < ℓ := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hℓ
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hPenalty : (n + 1 : ℝ) * (4 * Real.exp (-(a ^ 2) / (8 * t))) ≤ 4 := by
    have he : -(a ^ 2) / (8 * t) = -ℓ := by
      rw [show a ^ 2 = 8 * t * ℓ from Real.sq_sqrt (by positivity)]
      field_simp [ht.ne']
      ring
    rw [he, Real.exp_neg, show Real.exp ℓ = (n + 2 : ℝ) from Real.exp_log (by positivity)]
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    apply (div_le_iff₀ (show (0 : ℝ) < n + 2 by positivity)).mpr
    linarith
  have hSmall : (1 + 2 * a / R) ^ P ≤ (1 + c₁) ^ P * (1 + s) ^ P := by
    have haEq : a = Real.sqrt 8 * Real.sqrt (t * ℓ) := by
      dsimp only [a]
      rw [show 8 * t * ℓ = 8 * (t * ℓ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    rw [haEq, show 2 * (Real.sqrt 8 * Real.sqrt (t * ℓ)) / R = c₁ * s by dsimp [c₁, s]; ring]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hWide : Real.sqrt (2 * t) / (R / 2) ≤ c₂ * s := by
    have he : Real.sqrt (2 * t) ≤ Real.sqrt (2 / Real.log 2) * Real.sqrt (t * ℓ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.log 2)]
      apply Real.sqrt_le_sqrt
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith only [mul_le_mul_of_nonneg_left hℓ (show 0 ≤ 2 * t by positivity)]
    have hb : Real.sqrt (2 * t) / R ≤ (Real.sqrt (2 / Real.log 2) * Real.sqrt (t * ℓ)) / R :=
      div_le_div_of_nonneg_right he hR.le
    change _ ≤ (2 * Real.sqrt (2 / Real.log 2)) * (Real.sqrt (t * ℓ) / R)
    have h := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)
    convert h using 1 <;> ring
  have hW : (1 + Real.sqrt (2 * t) / (R / 2)) ^ P ≤ (1 + c₂) ^ P * (1 + s) ^ P := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hWide, hc₂, hs]
  have hS := hSingle (L := L) (R := R / 2) (t := 2 * t) (by positivity) (by positivity)
  have hSing : (∫ x : PAMTorus L, uvScaledRelativeWeight (R / 2) P x *
      compactTorusHeat4 L (2 * t) x) ≤ K * ((1 + c₂) ^ P * (1 + s) ^ P) :=
    hS.trans (mul_le_mul_of_nonneg_left hW hK)
  have hBound := compactIndependentHeat4_flagged_diameter_threshold (n := n) (L := L) hR ht ha P flag
  refine hBound.trans ((add_le_add hSmall (mul_le_mul hPenalty hSing ?_ (by norm_num))).trans_eq ?_)
  · exact integral_nonneg fun x ↦ mul_nonneg
      (zero_le_one.trans (uvScaledRelativeWeight_one_le (R := R / 2) (by positivity) P x))
      (periodHeat4Real_nonneg _ _ _)
  · change (1 + c₁) ^ P * (1 + s) ^ P + 4 * (K * ((1 + c₂) ^ P * (1 + s) ^ P)) =
      C * (1 + s) ^ P
    dsimp only [C]
    ring

/-- The spatial weight of the relative heat law has a logarithmic
moment factor in the number of endpoints, with a constant uniform
in the arity, heat time, radius and period. -/
theorem compactDiagonalProfile4_diameter_moment_log (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {L R t : ℝ} [Fact (0 < L)], 0 < R → 0 < t →
      (∫ z : Fin n → PAMTorus L, uvScaledExteriorWeight R P z * compactDiagonalProfile4 L t z) ≤
        C * (1 + Real.sqrt (t * Real.log (n + 2 : ℝ)) / R) ^ P := by
  obtain ⟨C,hC,h⟩ := compactIndependentHeat4_flagged_diameter_moment_log P
  refine ⟨C,hC,?_⟩
  intro n L R t hL hR ht
  rw [compactDiagonalProfile4_diameter_moment_eq hR ht P]
  have he (z : Fin (n+1) → PAMTorus L) : flaggedHeatIncrements4 (fun _ ↦ false) z = z := by
    funext j; rfl
  simpa only [he,independentHeatDiameterWeight] using h (n := n) (L := L) hR ht (fun _ ↦ false)

end PAM4D
