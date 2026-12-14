import PAM4D.EndpointSmoothing
import PAM4D.PhysicalDiagonalWeight

/-! Weighted moments of the mixed-time relative heat density on the compact torus. -/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

/-- Heat smoothing in relative coordinates, with time `s` for the common
increment and time `t` for each independent exterior increment. -/
def compactMixedDiagonalProfile4 {n : ℕ} (L s t : ℝ) [Fact (0 < L)] (z : Fin n → PAMTorus L) : ℝ :=
  ∫ y, compactTorusHeat4 L s y * ∏ j, compactTorusHeat4 L t (z j - y)

theorem compactMixedDiagonalProfile4_same {n : ℕ} (L t : ℝ) [Fact (0 < L)] :
    compactMixedDiagonalProfile4 (n := n) L t t = compactDiagonalProfile4 L t := rfl

private theorem compactMixedDiagonalIntegrand_measurable {n : ℕ} (L s t : ℝ) [Fact (0 < L)] :
    Measurable (fun q : PAMTorus L × (Fin n → PAMTorus L) =>
      compactTorusHeat4 L s q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)) :=
  ((compactTorusHeat4_measurable L s).comp measurable_fst).mul (Finset.measurable_prod _ fun j _ =>
    (compactTorusHeat4_measurable L t).comp (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst))

theorem compactMixedDiagonalProfile4_measurable {n : ℕ} (L s t : ℝ) [Fact (0 < L)] :
    Measurable (compactMixedDiagonalProfile4 (n := n) L s t) :=
  ((compactMixedDiagonalIntegrand_measurable (n := n) L s t).stronglyMeasurable.integral_prod_left'
    (μ := (volume : Measure (PAMTorus L)))).measurable

theorem compactMixedDiagonalProfile4_nonneg {n : ℕ} (L s t : ℝ) [Fact (0 < L)] (z : Fin n → PAMTorus L) :
    0 ≤ compactMixedDiagonalProfile4 L s t z :=
  integral_nonneg fun y => mul_nonneg (periodHeat4Real_nonneg L s (torusRepresentative4 L y))
    (Finset.prod_nonneg fun j _ => periodHeat4Real_nonneg L t (torusRepresentative4 L (z j - y)))

theorem compactMixedDiagonalProfile4_single (L : ℝ) [Fact (0 < L)] {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z : Fin 1 → PAMTorus L) : compactMixedDiagonalProfile4 L s t z = compactTorusHeat4 L (t + s) (z 0) := by
  simp only [compactMixedDiagonalProfile4, Fin.prod_univ_one, mul_comm (compactTorusHeat4 L s _)]
  simpa only [sub_zero] using compactTorusHeat4_semigroup L ht hs (z 0) 0

/-- Intrinsic torus distance to the origin, measured at scale `R`. -/
def uvScaledRelativeWeight (R : ℝ) (P : ℕ) {L : ℝ} [Fact (0 < L)] (x : PAMTorus L) : ℝ :=
  (1 + dist x 0 / R) ^ P

/-- Intrinsic diameter of the exterior and its anchor, measured at scale `R`. -/
def uvScaledExteriorWeight {n : ℕ} (R : ℝ) (P : ℕ) {L : ℝ} [Fact (0 < L)] (z : Fin n → PAMTorus L) : ℝ :=
  (1 + uvVertexDiameter (Fin.cons 0 z) / R) ^ P

theorem uvScaledExteriorWeight_one {n : ℕ} (P : ℕ) {L : ℝ} [Fact (0 < L)] :
    uvScaledExteriorWeight (n := n) (L := L) 1 P = uvExteriorWeight P := by
  funext z
  simp [uvScaledExteriorWeight, uvExteriorWeight]

theorem uvScaledRelativeWeight_continuous (R : ℝ) (P : ℕ) (L : ℝ) [Fact (0 < L)] :
    Continuous (uvScaledRelativeWeight R P : PAMTorus L → ℝ) :=
  (continuous_const.add ((continuous_id.dist continuous_const).div_const R)).pow P

theorem uvScaledExteriorWeight_continuous {n : ℕ} (R : ℝ) (P : ℕ) (L : ℝ) [Fact (0 < L)] :
    Continuous (uvScaledExteriorWeight R P : (Fin n → PAMTorus L) → ℝ) := by
  have hCons : Continuous
      (Fin.cons (α := fun _ => PAMTorus L) 0 : (Fin n → PAMTorus L) → Fin (n + 1) → PAMTorus L) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_const
    · simpa only [Fin.cons_succ] using continuous_apply j
  unfold uvScaledExteriorWeight uvVertexDiameter
  apply (continuous_const.add ((?_ : Continuous _).div_const R)).pow
  apply Continuous.finset_sup'_apply
  intro p _
  exact ((continuous_apply p.1).comp hCons).dist ((continuous_apply p.2).comp hCons)

theorem uvScaledRelativeWeight_one_le {R : ℝ} (hR : 0 < R) (P : ℕ) {L : ℝ} [Fact (0 < L)]
    (x : PAMTorus L) : 1 ≤ uvScaledRelativeWeight R P x :=
  one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hR.le))

theorem uvScaledExteriorWeight_one_le {n : ℕ} {R : ℝ} (hR : 0 < R) (P : ℕ) {L : ℝ} [Fact (0 < L)]
    (z : Fin n → PAMTorus L) : 1 ≤ uvScaledExteriorWeight R P z :=
  one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (uvVertexDiameter_nonneg _) hR.le))

theorem uvScaledExteriorWeight_star_le {n : ℕ} {R : ℝ} (hR : 0 < R) (P : ℕ) {L : ℝ} [Fact (0 < L)]
    (z : Fin n → PAMTorus L) (y : PAMTorus L) :
    uvScaledExteriorWeight R P z ≤ uvScaledRelativeWeight R P y * ∏ j, uvScaledRelativeWeight R P (z j - y) := by
  let x : Fin (n + 1) → PAMTorus L := Fin.cons 0 z
  let w (a : Fin (n + 1)) := 1 + dist (x a) y / R
  have hw (a : Fin (n + 1)) : 1 ≤ w a := le_add_of_nonneg_right (div_nonneg dist_nonneg hR.le)
  let wN (a : Fin (n + 1)) : ℝ≥0 := ⟨w a, zero_le_one.trans (hw a)⟩
  have hW (a : Fin (n + 1)) : 1 ≤ wN a := hw a
  have hPair (a b : Fin (n + 1)) : 1 + dist (x a) (x b) / R ≤ ∏ j, w j := by
    by_cases hab : a = b
    · subst b
      have hN : (1 : ℝ≥0) ≤ ∏ j, wN j := one_le_prod' (fun j _ => hW j)
      simpa only [dist_self, zero_div, add_zero, NNReal.coe_prod, NNReal.coe_one] using (NNReal.coe_le_coe.mpr hN)
    calc
      _ ≤ 1 + (dist (x a) y / R + dist (x b) y / R) := by
        rw [← add_div]
        apply add_le_add_left
        exact div_le_div_of_nonneg_right (by simpa only [dist_comm y (x b)] using dist_triangle (x a) y (x b)) hR.le
      _ ≤ w a * w b := by
        dsimp [w]
        nlinarith only [mul_nonneg (div_nonneg (dist_nonneg : 0 ≤ dist (x a) y) hR.le)
          (div_nonneg (dist_nonneg : 0 ≤ dist (x b) y) hR.le)]
      _ = ∏ j ∈ ({a,b} : Finset (Fin (n + 1))), w j := by simp [hab]
      _ ≤ _ := by
        have hN := prod_le_prod_of_subset_of_one_le' (subset_univ ({a,b} : Finset (Fin (n + 1))))
          (fun j _ _ => hW j)
        simpa only [NNReal.coe_prod] using (NNReal.coe_le_coe.mpr hN)
  have hDiam : 1 + uvVertexDiameter x / R ≤ ∏ j, w j := by
    have h : uvVertexDiameter x ≤ ((∏ j, w j) - 1) * R := by
      unfold uvVertexDiameter
      apply Finset.sup'_le
      intro ab _
      exact (div_le_iff₀ hR).mp (by linarith [hPair ab.1 ab.2])
    have h' := (div_le_iff₀ hR).mpr h
    linarith
  calc
    _ ≤ (∏ j, w j) ^ P := pow_le_pow_left₀ (by
      exact add_nonneg zero_le_one (div_nonneg (uvVertexDiameter_nonneg _) hR.le)) hDiam _
    _ = _ := by
      rw [← Finset.prod_pow, Fin.prod_univ_succ]
      simp [w, x, uvScaledRelativeWeight, dist_comm (0 : PAMTorus L) y, dist_eq_norm]

private theorem scaledTorusWeight_le (L : ℝ) [Fact (0 < L)] {R : ℝ} (hR : 0 < R) (P : ℕ)
    (x : PAMTorus L) : ENNReal.ofReal (uvScaledRelativeWeight R P x) ≤ compactTorusHeatWeight L R P x := by
  unfold compactTorusHeatWeight periodHeatWeight
  apply le_iInf
  intro k
  have h := torusProjection4_dist_le_lift L (torusRepresentative4 L x + gridPoint L k)
  rw [torusProjection4_add_grid, torusProjection4_representative] at h
  apply ENNReal.ofReal_le_ofReal
  unfold heatWeight uvScaledRelativeWeight
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (div_le_div_of_nonneg_right h hR.le) 1) P

/-- An intrinsic one-edge moment for all positive radii and heat times. -/
theorem compactTorusHeat4_scaled_weighted (P : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {L R t : ℝ} [Fact (0 < L)], 0 < R → 0 < t →
      (∫ x, uvScaledRelativeWeight R P x * compactTorusHeat4 L t x) ≤
        K * (1 + Real.sqrt t / R) ^ P := by
  obtain ⟨K, hK, hBound⟩ := periodHeat4_weight_moment P
  refine ⟨K, hK, ?_⟩
  intro L R t hL hR ht
  let F (x : PAMTorus L) := uvScaledRelativeWeight R P x * compactTorusHeat4 L t x
  have hF : Measurable F := (uvScaledRelativeWeight_continuous R P L).measurable.mul (compactTorusHeat4_measurable L t)
  have h₀ (x : PAMTorus L) : 0 ≤ F x := mul_nonneg
    (zero_le_one.trans (uvScaledRelativeWeight_one_le hR P x)) (periodHeat4Real_nonneg _ _ _)
  have hMass : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal (K * (1 + Real.sqrt t / R) ^ P) := by
    calc
      _ ≤ ∫⁻ x, compactTorusHeatWeight L R P x * ENNReal.ofReal (compactTorusHeat4 L t x) := by
        apply lintegral_mono
        intro x
        dsimp [F]
        rw [ENNReal.ofReal_mul (zero_le_one.trans (uvScaledRelativeWeight_one_le hR P x))]
        exact mul_le_mul_right' (scaledTorusWeight_le L hR P x) _
      _ ≤ ∫⁻ x in periodCell L, periodHeatWeight L R P x * periodHeat4 L t x := by
        rw [← (torusProjection4_measurePreserving L).lintegral_comp ((compactTorusHeatWeight_measurable L R P).mul
          (compactTorusHeat4_measurable L t).ennreal_ofReal)]
        simp only [compactTorusHeatWeight_projection, compactTorusHeat4_projection, periodHeat4Real]
        exact lintegral_mono fun x => mul_le_mul_left' ENNReal.ofReal_toReal_le _
      _ ≤ _ := hBound hL.out hR ht
  change (∫ x, F x) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h₀) hF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hMass

private theorem compactMixedDiagonalProfile4_weighted_product {n : ℕ} (L : ℝ) [hL : Fact (0 < L)]
    {R s t : ℝ} (hR : 0 < R) (hs : 0 < s) (ht : 0 < t) (P : ℕ) :
    Integrable (fun z : Fin n → PAMTorus L => uvScaledExteriorWeight R P z *
      ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖) ∧
    uvWeightedL1 volume (uvScaledExteriorWeight R P) (fun z : Fin n → PAMTorus L =>
      (compactMixedDiagonalProfile4 L s t z : ℂ)) ≤
      (∫ y, uvScaledRelativeWeight R P y * compactTorusHeat4 L s y) *
      (∫ y, uvScaledRelativeWeight R P y * compactTorusHeat4 L t y) ^ n := by
  let w := uvScaledExteriorWeight R P (n := n) (L := L)
  let W := uvScaledRelativeWeight R P (L := L)
  let E (v : ℝ) (x : PAMTorus L) := W x * compactTorusHeat4 L v x
  let Z := PAMTorus L × (Fin n → PAMTorus L)
  let F (yz : Z) := w yz.2 * (compactTorusHeat4 L s yz.1 * ∏ j, compactTorusHeat4 L t (yz.2 j - yz.1))
  let G (yz : Z) := E s yz.1 * ∏ j, E t (yz.2 j - yz.1)
  have hH₀ (v : ℝ) (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L v x := periodHeat4Real_nonneg _ _ _
  have hW₀ (x : PAMTorus L) : 0 ≤ W x := zero_le_one.trans (uvScaledRelativeWeight_one_le hR P x)
  have hE₀ (v : ℝ) (x : PAMTorus L) : 0 ≤ E v x := mul_nonneg (hW₀ x) (hH₀ v x)
  have hF₀ (yz : Z) : 0 ≤ F yz := mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hR P yz.2))
    (mul_nonneg (hH₀ s _) (Finset.prod_nonneg fun _ _ => hH₀ t _))
  have hDom (yz : Z) : F yz ≤ G yz := by
    change w yz.2 * (compactTorusHeat4 L s yz.1 * ∏ j, compactTorusHeat4 L t (yz.2 j - yz.1)) ≤
      (W yz.1 * compactTorusHeat4 L s yz.1) * ∏ j, W (yz.2 j - yz.1) * compactTorusHeat4 L t (yz.2 j - yz.1)
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_star_le hR P yz.2 yz.1)
      (mul_nonneg (hH₀ s _) (Finset.prod_nonneg fun _ _ => hH₀ t _))
  have hCoord (j : Fin n) : Measurable (fun yz : Z => yz.2 j - yz.1) :=
    ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst
  have hW : Continuous W := uvScaledRelativeWeight_continuous R P L
  have hE (v : ℝ) : Measurable (E v) := hW.measurable.mul (compactTorusHeat4_measurable L v)
  have hF : Measurable F := ((uvScaledExteriorWeight_continuous R P L).measurable.comp measurable_snd).mul
    (compactMixedDiagonalIntegrand_measurable L s t)
  have hG : Measurable G := ((hE s).comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => (hE t).comp (hCoord j))
  obtain ⟨A, hA⟩ := (isCompact_range hW).bddAbove
  have hWA (x : PAMTorus L) : W x ≤ A := hA (mem_range_self x)
  have hA₀ : 0 ≤ A := (hW₀ 0).trans (hWA 0)
  obtain ⟨C, hC, hHeatBound⟩ := periodHeat4Real_uniform
  let B (v : ℝ) := A * (C * (v⁻¹ ^ 2 + L⁻¹ ^ 4))
  have hB (v : ℝ) : 0 ≤ B v := by dsimp [B]; positivity
  have hEB {v : ℝ} (hv : 0 < v) (x : PAMTorus L) : E v x ≤ B v :=
    mul_le_mul (hWA x) (hHeatBound hL.out hv _) (hH₀ v x) hA₀
  have hGI : Integrable G := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (B s * B t ^ n) ?_)
    exact .of_forall fun yz => by
      change ‖E s yz.1 * ∏ j, E t (yz.2 j - yz.1)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hE₀ s _) (Finset.prod_nonneg fun _ _ => hE₀ t _))]
      have hProd := Finset.prod_le_prod (s := (univ : Finset (Fin n)))
        (fun j _ => hE₀ t (yz.2 j - yz.1)) (fun j _ => hEB ht (yz.2 j - yz.1))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
      exact mul_le_mul (hEB hs _) hProd (Finset.prod_nonneg fun _ _ => hE₀ t _) (hB s)
  have hFI : Integrable F := hGI.mono' hF.aestronglyMeasurable
    (.of_forall fun yz => by rw [Real.norm_of_nonneg (hF₀ yz)]; exact hDom yz)
  have hInner (y : PAMTorus L) :
      (∫ z : Fin n → PAMTorus L, G (y, z)) = E s y * (∫ x, E t x) ^ n := by
    simp only [G, integral_const_mul]
    have hShift : (∫ x, E t (x - y)) = ∫ x, E t x := by
      simp only [sub_eq_add_neg]
      exact integral_add_right_eq_self (E t) (-y)
    rw [integral_fintype_prod_eq_prod (Fin n) (fun _ x => E t (x - y))]
    simp only [hShift, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hGMass : (∫ yz, G yz) = (∫ y, E s y) * (∫ x, E t x) ^ n := by
    change (∫ yz, G yz ∂(volume : Measure (PAMTorus L)).prod volume) = _
    rw [integral_prod G hGI]
    simp_rw [hInner, integral_mul_const]
  have hProfile (z : Fin n → PAMTorus L) :
      w z * ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖ = ∫ y, F (y, z) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (compactMixedDiagonalProfile4_nonneg L s t z)]
    exact (integral_const_mul (w z) _).symm
  refine ⟨?_, ?_⟩
  · change Integrable (fun z => w z * ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖)
    simp_rw [hProfile]
    exact hFI.swap.integral_prod_left
  · change (∫ z, w z * ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖) ≤ _
    simp_rw [hProfile]
    rw [← integral_prod_symm F hFI, ← hGMass]
    exact integral_mono hFI hGI hDom

theorem compactMixedDiagonalProfile4_integrable_mass {n : ℕ} (L : ℝ) [hL : Fact (0 < L)]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (compactMixedDiagonalProfile4 (n := n) L s t) ∧
      (∫ z, compactMixedDiagonalProfile4 (n := n) L s t z) = 1 := by
  let Z := PAMTorus L × (Fin n → PAMTorus L)
  let G (q : Z) := compactTorusHeat4 L s q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_uniform
  let B (v : ℝ) := C * (v⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hB (v : ℝ) : 0 ≤ B v := by dsimp [B]; positivity
  have hHeat {v : ℝ} (hv : 0 < v) (x : PAMTorus L) : compactTorusHeat4 L v x ≤ B v := hBound hL.out hv _
  have hNon (v : ℝ) (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L v x := periodHeat4Real_nonneg _ _ _
  have hInt : Integrable G ((volume : Measure (PAMTorus L)).prod volume) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound
      (compactMixedDiagonalIntegrand_measurable (n := n) L s t).aestronglyMeasurable (B s * B t ^ n) ?_)
    exact .of_forall fun q => by
      change ‖compactTorusHeat4 L s q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hNon s _) (Finset.prod_nonneg fun _ _ => hNon t _))]
      have hProd := Finset.prod_le_prod (s := (univ : Finset (Fin n)))
        (fun j _ => hNon t (q.2 j - q.1)) (fun j _ => hHeat ht (q.2 j - q.1))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
      exact mul_le_mul (hHeat hs _) hProd (Finset.prod_nonneg fun _ _ => hNon t _) (hB s)
  refine ⟨hInt.swap.integral_prod_left, ?_⟩
  change (∫ z, ∫ y, G (y, z)) = 1
  rw [← integral_prod_symm G hInt, integral_prod G hInt]
  have hInner (y : PAMTorus L) : (∫ z : Fin n → PAMTorus L, G (y, z)) = compactTorusHeat4 L s y := by
    have hShift : (∫ x, compactTorusHeat4 L t (x - y)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (integral_add_right_eq_self (compactTorusHeat4 L t) (-y)).trans (compactTorusHeat4_mass L ht)
    simp only [G, integral_const_mul]
    rw [integral_fintype_prod_eq_prod (Fin n) (fun _ x => compactTorusHeat4 L t (x - y))]
    simp [hShift]
  simpa only [hInner] using compactTorusHeat4_mass L hs

theorem compactMixedDiagonalProfile4_weighted (P : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {L R s t : ℝ} [Fact (0 < L)], 0 < R → 0 < s → 0 < t →
      Integrable (fun z : Fin n → PAMTorus L => uvScaledExteriorWeight R P z *
        ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖) ∧
      uvWeightedL1 volume (uvScaledExteriorWeight R P) (fun z : Fin n → PAMTorus L =>
        (compactMixedDiagonalProfile4 L s t z : ℂ)) ≤
        (K * (1 + Real.sqrt s / R) ^ P) * (K * (1 + Real.sqrt t / R) ^ P) ^ n := by
  obtain ⟨K, hK, hBound⟩ := compactTorusHeat4_scaled_weighted P
  refine ⟨K, hK, ?_⟩
  intro n L R s t hL hR hs ht
  obtain ⟨hI, hProd⟩ := compactMixedDiagonalProfile4_weighted_product (n := n) L hR hs ht P
  have hNonneg (x : PAMTorus L) : 0 ≤ uvScaledRelativeWeight R P x :=
    zero_le_one.trans (uvScaledRelativeWeight_one_le hR P x)
  have hI₀ (v : ℝ) : 0 ≤ ∫ x, uvScaledRelativeWeight R P x * compactTorusHeat4 L v x :=
    integral_nonneg (fun x => mul_nonneg (hNonneg x) (periodHeat4Real_nonneg _ _ _))
  refine ⟨hI, hProd.trans ?_⟩
  exact mul_le_mul (hBound (L := L) hR hs)
    (pow_le_pow_left₀ (hI₀ t) (hBound (L := L) hR ht) n) (pow_nonneg (hI₀ t) _) (by positivity)

/-- Uniform in the period and radius if each heat time is at most a fixed
multiple of the squared radius. -/
theorem compactMixedDiagonalProfile4_weighted_at_scale (P : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} {L R s t : ℝ} [Fact (0 < L)],
      0 < R → 0 < s → 0 < t → s ≤ C * R ^ 2 → t ≤ C * R ^ 2 →
      Integrable (fun z : Fin n → PAMTorus L => uvScaledExteriorWeight R P z *
        ‖(compactMixedDiagonalProfile4 L s t z : ℂ)‖) ∧
      uvWeightedL1 volume (uvScaledExteriorWeight R P) (fun z : Fin n → PAMTorus L =>
        (compactMixedDiagonalProfile4 L s t z : ℂ)) ≤ B ^ (n + 1) := by
  obtain ⟨K, hK, hBound⟩ := compactMixedDiagonalProfile4_weighted P
  let B := K * (1 + Real.sqrt C) ^ P
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n L R s t hL hR hs ht hsR htR
  obtain ⟨hI, hNorm⟩ := hBound (n := n) (L := L) hR hs ht
  refine ⟨hI, hNorm.trans ?_⟩
  have hScale {v : ℝ} (hv : v ≤ C * R ^ 2) : Real.sqrt v / R ≤ Real.sqrt C := by
    apply (div_le_iff₀ hR).mpr
    exact (Real.sqrt_le_sqrt hv).trans_eq (by rw [Real.sqrt_mul hC, Real.sqrt_sq hR.le])
  have hKscale {v : ℝ} (hv : v ≤ C * R ^ 2) : K * (1 + Real.sqrt v / R) ^ P ≤ B :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left (hScale hv) 1) _) hK
  rw [pow_succ']
  exact mul_le_mul (hKscale hsR) (pow_le_pow_left₀ (by positivity) (hKscale htR) n) (by positivity)
    (by dsimp [B]; positivity)

end PAM4D
