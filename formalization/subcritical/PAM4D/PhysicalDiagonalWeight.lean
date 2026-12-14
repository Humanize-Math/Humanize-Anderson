import PAM4D.PhysicalMean
import PAM4D.SpatialProfiles

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

/-- The exterior diameter in the anchored profile. -/
def uvExteriorWeight {n : ℕ} (P : ℕ) {L : ℝ} [Fact (0 < L)] (z : Fin n → PAMTorus L) : ℝ :=
  (1 + uvVertexDiameter (Fin.cons 0 z)) ^ P

theorem uvExteriorWeight_continuous {n : ℕ} (P : ℕ) (L : ℝ) [Fact (0 < L)] :
    Continuous (uvExteriorWeight P : (Fin n → PAMTorus L) → ℝ) := by
  have hCons : Continuous
      (Fin.cons (α := fun _ => PAMTorus L) 0 : (Fin n → PAMTorus L) → Fin (n + 1) → PAMTorus L) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_const
    · simpa only [Fin.cons_succ] using continuous_apply j
  unfold uvExteriorWeight uvVertexDiameter
  apply (continuous_const.add ?_).pow
  apply Continuous.finset_sup'_apply
  intro p _
  exact ((continuous_apply p.1).comp hCons).dist ((continuous_apply p.2).comp hCons)

theorem uvExteriorWeight_one_le {n : ℕ} (P : ℕ) {L : ℝ} [Fact (0 < L)] (z : Fin n → PAMTorus L) :
    1 ≤ uvExteriorWeight P z := one_le_pow₀ (le_add_of_nonneg_right (uvVertexDiameter_nonneg _))

private theorem uvExteriorWeight_star_le {n : ℕ} (P : ℕ) {L : ℝ} [Fact (0 < L)]
    (z : Fin n → PAMTorus L) (y : PAMTorus L) :
    uvExteriorWeight P z ≤ uvPhysicalRelativeWeight P y * ∏ j, uvPhysicalRelativeWeight P (z j - y) := by
  let x : Fin (n + 1) → PAMTorus L := Fin.cons 0 z
  let w (a : Fin (n + 1)) := 1 + dist (x a) y
  have hw (a : Fin (n + 1)) : 1 ≤ w a := le_add_of_nonneg_right dist_nonneg
  let wN (a : Fin (n + 1)) : ℝ≥0 := ⟨w a, zero_le_one.trans (hw a)⟩
  have hW (a : Fin (n + 1)) : 1 ≤ wN a := hw a
  have hPair (a b : Fin (n + 1)) : 1 + dist (x a) (x b) ≤ ∏ j, w j := by
    by_cases hab : a = b
    · subst b
      have hN : (1 : ℝ≥0) ≤ ∏ j, wN j := one_le_prod' (fun j _ => hW j)
      simpa only [dist_self, add_zero, NNReal.coe_prod, NNReal.coe_one] using (NNReal.coe_le_coe.mpr hN)
    calc
      _ ≤ 1 + (dist (x a) y + dist (x b) y) := by
        apply add_le_add_left
        simpa only [dist_comm y (x b)] using dist_triangle (x a) y (x b)
      _ ≤ w a * w b := by
        dsimp [w]
        nlinarith only [mul_nonneg (dist_nonneg : 0 ≤ dist (x a) y) (dist_nonneg : 0 ≤ dist (x b) y)]
      _ = ∏ j ∈ ({a,b} : Finset (Fin (n + 1))), w j := by simp [hab]
      _ ≤ _ := by
        have hN := prod_le_prod_of_subset_of_one_le' (subset_univ ({a,b} : Finset (Fin (n + 1))))
          (fun j _ _ => hW j)
        simpa only [NNReal.coe_prod] using (NNReal.coe_le_coe.mpr hN)
  have hDiam : 1 + uvVertexDiameter x ≤ ∏ j, w j := by
    have h : uvVertexDiameter x ≤ (∏ j, w j) - 1 := by
      unfold uvVertexDiameter
      apply Finset.sup'_le
      intro ab _
      linarith [hPair ab.1 ab.2]
    linarith
  calc
    _ ≤ (∏ j, w j) ^ P := pow_le_pow_left₀ (by linarith [uvVertexDiameter_nonneg x]) hDiam _
    _ = _ := by
      rw [← Finset.prod_pow, Fin.prod_univ_succ]
      simp [w, x, uvPhysicalRelativeWeight, dist_comm (0 : PAMTorus L) y, dist_eq_norm]

private theorem weightedCompactHeatEdge (P : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {L t : ℝ} [Fact (0 < L)], 0 < t → t ≤ 1 →
      (∫ x, uvPhysicalRelativeWeight P x * compactTorusHeat4 L t x) ≤ D := by
  obtain ⟨D, hD, hBound⟩ := physicalUVDiagonal4_weighted P
  refine ⟨D, hD, ?_⟩
  intro L t hL ht ht₁
  have h := (hBound (L := L) (δ := t / 2) (by linarith) (by linarith)).2
  unfold uvWeightedL1 physicalUVDiagonal4 at h
  rw [show t / 2 + t / 2 = t by ring] at h
  have hN (x : PAMTorus L) : ‖(compactTorusHeat4 L t x : ℂ)‖ = compactTorusHeat4 L t x := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (periodHeat4Real_nonneg L t (torusRepresentative4 L x))
  simpa only [hN] using h

/-- Weighted diagonal mass costs one weighted heat moment for each leaf. The
    estimate is uniform in the period and positive smoothing time at most one. -/
theorem compactDiagonalProfile4_weighted (P : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {n : ℕ} {L t : ℝ} [Fact (0 < L)], 0 < t → t ≤ 1 →
      Integrable (fun z : Fin n → PAMTorus L => uvExteriorWeight P z *
        ‖(compactDiagonalProfile4 L t z : ℂ)‖) ∧
      uvWeightedL1 volume (uvExteriorWeight P) (fun z : Fin n → PAMTorus L => (compactDiagonalProfile4 L t z : ℂ)) ≤
        D ^ (n + 1) := by
  obtain ⟨D, hD, hBound⟩ := weightedCompactHeatEdge P
  refine ⟨D, hD, ?_⟩
  intro n L t hL ht ht₁
  let H := compactTorusHeat4 L t
  let w := uvExteriorWeight P (n := n) (L := L)
  let W := uvPhysicalRelativeWeight P (L := L)
  let E (x : PAMTorus L) := W x * H x
  let Z := PAMTorus L × (Fin n → PAMTorus L)
  let F (yz : Z) := w yz.2 * (H yz.1 * ∏ j, H (yz.2 j - yz.1))
  let G (yz : Z) := E yz.1 * ∏ j, E (yz.2 j - yz.1)
  have hH₀ (x : PAMTorus L) : 0 ≤ H x := periodHeat4Real_nonneg _ _ _
  have hE₀ (x : PAMTorus L) : 0 ≤ E x :=
    mul_nonneg (zero_le_one.trans (uvPhysicalRelativeWeight_one_le P x)) (hH₀ x)
  have hF₀ (yz : Z) : 0 ≤ F yz := mul_nonneg (zero_le_one.trans (uvExteriorWeight_one_le P yz.2))
    (mul_nonneg (hH₀ _) (Finset.prod_nonneg fun _ _ => hH₀ _))
  have hDom (yz : Z) : F yz ≤ G yz := by
    change w yz.2 * (H yz.1 * ∏ j, H (yz.2 j - yz.1)) ≤
      (W yz.1 * H yz.1) * ∏ j, W (yz.2 j - yz.1) * H (yz.2 j - yz.1)
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (uvExteriorWeight_star_le P yz.2 yz.1)
      (mul_nonneg (hH₀ _) (Finset.prod_nonneg fun _ _ => hH₀ _))
  have hCoord (j : Fin n) : Measurable (fun yz : Z => yz.2 j - yz.1) :=
    ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst
  have hH : Measurable H := compactTorusHeat4_measurable L t
  have hE : Measurable E := (uvPhysicalRelativeWeight_measurable P L).mul hH
  have hF : Measurable F := ((uvExteriorWeight_continuous P L).measurable.comp measurable_snd).mul
    ((hH.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => hH.comp (hCoord j)))
  have hG : Measurable G := (hE.comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => hE.comp (hCoord j))
  have hW : Continuous W := (continuous_const.add (continuous_id.dist continuous_const)).pow _
  obtain ⟨R, hR⟩ := (isCompact_range hW).bddAbove
  have hWR (x : PAMTorus L) : W x ≤ R := hR (mem_range_self x)
  have hR₀ : 0 ≤ R := (zero_le_one.trans (uvPhysicalRelativeWeight_one_le P 0)).trans (hWR 0)
  obtain ⟨C, hC, hHeatBound⟩ := periodHeat4Real_uniform
  let B := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEB (x : PAMTorus L) : E x ≤ R * B :=
    mul_le_mul (hWR x) (hHeatBound hL.out ht _) (hH₀ _) hR₀
  have hGI : Integrable G := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable ((R * B) * (R * B) ^ n) ?_)
    exact .of_forall fun yz => by
      change ‖E yz.1 * ∏ j, E (yz.2 j - yz.1)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hE₀ _) (Finset.prod_nonneg fun _ _ => hE₀ _))]
      have hProd := Finset.prod_le_prod (s := (univ : Finset (Fin n)))
        (fun j _ => hE₀ (yz.2 j - yz.1)) (fun j _ => hEB (yz.2 j - yz.1))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
      exact mul_le_mul (hEB _) hProd (Finset.prod_nonneg fun _ _ => hE₀ _) (mul_nonneg hR₀ hB)
  have hFI : Integrable F := hGI.mono' hF.aestronglyMeasurable
    (.of_forall fun yz => by rw [Real.norm_of_nonneg (hF₀ yz)]; exact hDom yz)
  have hInner (y : PAMTorus L) :
      (∫ z : Fin n → PAMTorus L, G (y, z)) = E y * (∫ x, E x) ^ n := by
    simp only [G, integral_const_mul]
    have hShift : (∫ x, E (x - y)) = ∫ x, E x := by
      simp only [sub_eq_add_neg]
      exact integral_add_right_eq_self E (-y)
    rw [integral_fintype_prod_eq_prod (Fin n) (fun _ x => E (x - y))]
    simp only [hShift, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hGMass : (∫ yz, G yz) ≤ D ^ (n + 1) := by
    change (∫ yz, G yz ∂(volume : Measure (PAMTorus L)).prod volume) ≤ D ^ (n + 1)
    rw [integral_prod G hGI]
    simp_rw [hInner]
    rw [integral_mul_const, ← pow_succ']
    exact pow_le_pow_left₀ (integral_nonneg hE₀) (hBound (L := L) ht ht₁) _
  have hProfile (z : Fin n → PAMTorus L) :
      w z * ‖(compactDiagonalProfile4 L t z : ℂ)‖ = ∫ y, F (y, z) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (compactDiagonalProfile4_nonneg L t z)]
    exact (integral_const_mul (w z) _).symm
  refine ⟨?_, ?_⟩
  · change Integrable (fun z => w z * ‖(compactDiagonalProfile4 L t z : ℂ)‖)
    simp_rw [hProfile]
    exact hFI.swap.integral_prod_left
  · change (∫ z, w z * ‖(compactDiagonalProfile4 L t z : ℂ)‖) ≤ D ^ (n + 1)
    simp_rw [hProfile]
    rw [← integral_prod_symm F hFI]
    exact (integral_mono hFI hGI hDom).trans hGMass

theorem compactDiagonalProfile4_complement_weighted (P : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {n : ℕ} {L t : ℝ} [Fact (0 < L)], 0 < t → t ≤ 1 →
      ∀ {f : (Fin n → PAMTorus L) → ℂ}, Integrable f →
      Integrable (fun z => uvExteriorWeight P z * ‖f z‖) →
      uvWeightedL1 volume (uvExteriorWeight P) (fun z => f z - compactDiagonalProjection4 L t f z) ≤
        (1 + D ^ (n + 1)) * uvWeightedL1 volume (uvExteriorWeight P) f := by
  obtain ⟨D, hD, hDiag⟩ := compactDiagonalProfile4_weighted P
  refine ⟨D, hD, ?_⟩
  intro n L t hL ht ht₁ f hf hWeighted
  obtain ⟨hQI, hQBound⟩ := hDiag (n := n) (L := L) ht ht₁
  have hQIntegrable : Integrable (fun z : Fin n → PAMTorus L => (compactDiagonalProfile4 L t z : ℂ)) :=
    (compactDiagonalProfile4_integrable_mass (n := n) L ht).1.ofReal
  have h := uvMeanComplement_weighted volume (uvExteriorWeight_continuous P L).measurable
    (uvExteriorWeight_one_le P) hf hQIntegrable hWeighted hQI
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_left hQBound 1)
    (integral_nonneg fun z => mul_nonneg (zero_le_one.trans (uvExteriorWeight_one_le P z)) (norm_nonneg _))

end PAM4D
