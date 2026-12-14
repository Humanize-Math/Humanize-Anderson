import PAM4D.EndpointAnchoredNorm
import PAM4D.TaggedParametrixFourier

/-!
# Fourier conservation and the anchored bound for complete cumulant densities
-/

open Filter Function Finset MeasureTheory Set
open scoped BigOperators ContinuousMap ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem compactTorusCharacter_add_modes (k l : Grid 4) (x : T) :
    compactTorusCharacter L (k + l) x = compactTorusCharacter L k x * compactTorusCharacter L l x := by
  have h (r : Grid 4) : torusFourierMonomial (L := L) (-r) x = compactTorusCharacter L r x := by
    rw [torusFourierMonomial_eq_tagged, neg_neg]
    rfl
  rw [← h, ← h, ← h, neg_add, torusFourierMonomial_add]
  rfl

theorem compactTorusCharacter_nonconstant {k : Grid 4} (hk : k ≠ 0) :
    ∃ a : T, compactTorusCharacter L k a ≠ 1 := by
  by_contra! h
  have he : torusFourierMonomial (L := L) (-k) = torusFourierMonomial 0 := by
    rw [torusFourierMonomial_eq_tagged, neg_neg, torusFourierMonomial_zero]
    exact ContinuousMap.ext h
  have hEq : torusOperatorMode L (-k) = torusOperatorMode L 0 := by
    have hTo := congrArg (torusContinuousToL2 (L := L)) he
    change (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure T) ℂ) (torusFourierMonomial (-k)) =
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure T) ℂ) (torusFourierMonomial 0) at hTo
    rw [torusOperatorMode_toLp, torusOperatorMode_toLp] at hTo
    have hL : ((L ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (Fact.out : 0 < L).ne'
    exact smul_right_injective (PhysicalTorusL2 L) hL hTo
  have hInj := (torusOperatorMode_orthonormal L).linearIndependent.injective
  exact hk (by simpa only [neg_eq_zero] using hInj hEq)

variable {I : Type*} [Fintype I]

/-- Full Fourier test of a finite collection of physical endpoints. -/
def stationaryEndpointFourier (k : I → Grid 4) (F : (I → T) → ℂ) : ℂ :=
  ∫ z, (∏ i, compactTorusCharacter L (k i) (z i)) * F z

set_option maxHeartbeats 550000 in
/-- Common translation kills all Fourier configurations with nonzero
total lattice frequency. -/
theorem stationaryEndpointFourier_eq_zero (k : I → Grid 4) (F : (I → T) → ℂ)
    (hF : ∀ a z, F (fun i ↦ a + z i) = F z) (hk : ∑ i, k i ≠ 0) :
    stationaryEndpointFourier k F = 0 := by
  obtain ⟨a, ha⟩ := compactTorusCharacter_nonconstant (L := L) hk
  let e : (I → T) ≃ᵐ (I → T) := MeasurableEquiv.addLeft (fun _ : I ↦ a)
  have he : MeasurePreserving e (volume : Measure (I → T)) volume :=
    volume_preserving_pi (fun _ ↦ measurePreserving_add_left (volume : Measure T) a)
  have hSum (S : Finset I) : (∏ i ∈ S, compactTorusCharacter L (k i) a) = compactTorusCharacter L (∑ i ∈ S, k i) a := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using (taggedStochasticCharacter4_zero L a).symm
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, compactTorusCharacter_add_modes]
  have hf (z : I → T) : (∏ i, compactTorusCharacter L (k i) (a + z i)) * F (fun i ↦ a + z i) =
      compactTorusCharacter L (∑ i, k i) a * ((∏ i, compactTorusCharacter L (k i) (z i)) * F z) := by
    simp only [compactTorusCharacter_add, Finset.prod_mul_distrib, hF, hSum, mul_assoc]
  let C₀ := compactTorusCharacter L (∑ i, k i) a
  have hShift : (∫ z : I → T, (∏ i, compactTorusCharacter L (k i) (a + z i)) * F (fun i ↦ a + z i)) =
      stationaryEndpointFourier k F :=
    he.integral_comp' (fun z : I → T ↦ (∏ i, compactTorusCharacter L (k i) (z i)) * F z)
  have hFour : (∫ z : I → T, (∏ i, compactTorusCharacter L (k i) (a + z i)) * F (fun i ↦ a + z i)) =
      C₀ * stationaryEndpointFourier k F := by
    rw [stationaryEndpointFourier, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hf)
  have h : C₀ * stationaryEndpointFourier k F = stationaryEndpointFourier k F := hFour.symm.trans hShift
  have hZero : (compactTorusCharacter L (∑ i, k i) a - 1) * stationaryEndpointFourier k F = 0 := by
    change (C₀ - 1) * stationaryEndpointFourier k F = 0
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr ha)

/-- A stationary cumulant Fourier coefficient costs its relative mass and
exactly one Haar volume, regardless of the total number of endpoints. -/
theorem stationaryEndpointFourier_norm_le (k : I → Grid 4) (F : (I → T) → ℂ)
    (hFM : Measurable F) (hFI : Integrable F) (hF : ∀ a z, F (fun i ↦ a + z i) = F z)
    (i : I) (r : ℝ) : ENNReal.ofReal ‖stationaryEndpointFourier k F‖ ≤
      endpointAnchoredNorm r 0 F * ENNReal.ofReal (L ^ 4) := by
  unfold stationaryEndpointFourier
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  have hn (z : I → T) : ‖(∏ j, compactTorusCharacter L (k j) (z j)) * F z‖ = ‖F z‖ := by
    rw [norm_mul, norm_prod]
    simp only [compactTorusCharacter_norm, Finset.prod_const_one, one_mul]
  simp_rw [hn]
  rw [ofReal_integral_eq_lintegral_ofReal hFI.norm (.of_forall fun _ ↦ norm_nonneg _), ← torusVolume4 L,
    endpointAnchoredNorm_mul_volume r 0 F hFM hF i]
  simp only [endpointWeight, spatialWeight, Nat.cast_zero, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul, ofReal_norm_eq_enorm, le_refl]

theorem endpointAnchoredNorm_drop_weight {r : ℝ} (hr : 0 < r) (P : ℕ) (F : (I → T) → ℂ) :
    endpointAnchoredNorm r 0 F ≤ endpointAnchoredNorm r P F := by
  refine iSup_le fun i ↦ iSup_le fun x ↦ le_trans ?_ (endpointAnchoredSlice_le r P F i x)
  apply lintegral_mono
  intro z
  apply mul_le_mul_right'
  unfold endpointWeight spatialWeight
  simp only [Nat.cast_zero, Real.rpow_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg Metric.diam_nonneg hr.le))
    (Nat.cast_nonneg P))

/-- Compact frequency support and conservation eliminate one complete
four-dimensional mode. -/
theorem stationaryFourierConfigurations_card (S : Finset (Grid 4)) (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1) → ↥S)).filter
      (fun k ↦ ∑ i, (k i : Grid 4) = 0)).card ≤ S.card ^ n := by
  classical
  let U := (Finset.univ : Finset (Fin (n + 1) → ↥S)).filter (fun k ↦ ∑ i, (k i : Grid 4) = 0)
  let e (k : ↥U) : Fin n → ↥S := Fin.tail k.1
  have he : Injective e := by
    intro p q hpq
    apply Subtype.ext
    have hp := (Finset.mem_filter.mp p.2).2
    have hq := (Finset.mem_filter.mp q.2).2
    have hTail (i : Fin n) : p.1 i.succ = q.1 i.succ := congrFun hpq i
    have hSum : (∑ i : Fin n, (p.1 i.succ : Grid 4)) = ∑ i : Fin n, (q.1 i.succ : Grid 4) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hTail i)
    rw [Fin.sum_univ_succ, hSum] at hp
    rw [Fin.sum_univ_succ] at hq
    have hHead : p.1 0 = q.1 0 := Subtype.ext (add_right_cancel (hp.trans hq.symm))
    funext j
    exact Fin.cases hHead hTail j
  have h := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h

set_option maxHeartbeats 550000 in
/-- The tested cumulant on a finite band costs the number of free modes,
one Haar volume and the anchored norm. The normalization is the physical
Fourier factor for each endpoint. -/
theorem stationaryEndpointFourier_finiteBand_le (S : Finset (Grid 4)) (n : ℕ)
    (F : (Fin (n + 1) → T) → ℂ) (hFM : Measurable F) (hFI : Integrable F)
    (hF : ∀ a z, F (fun i ↦ a + z i) = F z)
    (test : (Fin (n + 1) → ↥S) → ℂ) {A C r : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hNorm : endpointAnchoredNorm r 0 F ≤ ENNReal.ofReal A) (hTest : ∀ k, ‖test k‖ ≤ C) :
    ‖((L⁻¹ ^ (4 * (n + 1)) : ℝ) : ℂ) *
      ∑ k : Fin (n + 1) → ↥S, test k * stationaryEndpointFourier (fun i ↦ (k i : Grid 4)) F‖ ≤
        (L⁻¹ ^ 4 * (S.card : ℝ)) ^ n * (C * A) := by
  classical
  have hL : 0 < L := Fact.out
  let U := (Finset.univ : Finset (Fin (n + 1) → ↥S)).filter (fun k ↦ ∑ i, (k i : Grid 4) = 0)
  let v (k : Fin (n + 1) → ↥S) := test k * stationaryEndpointFourier (fun i ↦ (k i : Grid 4)) F
  have hU : (∑ k ∈ U, v k) = ∑ k, v k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hk' : ∑ i, (k i : Grid 4) ≠ 0 := by
      simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    change test k * stationaryEndpointFourier (fun i ↦ (k i : Grid 4)) F = 0
    rw [stationaryEndpointFourier_eq_zero _ _ hF hk', mul_zero]
  have hK (k : Fin (n + 1) → ↥S) : ‖v k‖ ≤ C * (A * L ^ 4) := by
    change ‖test k * stationaryEndpointFourier (fun i ↦ (k i : Grid 4)) F‖ ≤ _
    rw [norm_mul]
    have h := (stationaryEndpointFourier_norm_le (fun i ↦ (k i : Grid 4)) F hFM hFI hF 0 r).trans
      (mul_le_mul_right' hNorm _)
    rw [← ENNReal.ofReal_mul hA] at h
    exact mul_le_mul (hTest k) ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h) (norm_nonneg _) hC
  have hBound : ‖∑ k, v k‖ ≤ (S.card : ℝ) ^ n * (C * (A * L ^ 4)) := by
    rw [← hU]
    calc
      _ ≤ ∑ k ∈ U, ‖v k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ U, C * (A * L ^ 4) := Finset.sum_le_sum fun k _ ↦ hK k
      _ = (U.card : ℝ) * (C * (A * L ^ 4)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Nat.cast_pow] using (show (U.card : ℝ) ≤ ((S.card ^ n : ℕ) : ℝ) from
          by exact_mod_cast stationaryFourierConfigurations_card S n)
  change ‖((L⁻¹ ^ (4 * (n + 1)) : ℝ) : ℂ) * ∑ k, v k‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  rw [mul_add 4 n 1, mul_one, pow_add, pow_mul L⁻¹ 4 n, mul_pow]
  have hInv : L⁻¹ ^ 4 * L ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
  calc
    _ = (L⁻¹ ^ 4) ^ n * (S.card : ℝ) ^ n * (C * A) * (L⁻¹ ^ 4 * L ^ 4) := by ring
    _ = _ := by rw [hInv, mul_one]

/-- A fixed physical Fourier box has uniformly bounded normalized lattice
cardinality over every period at least one. -/
theorem normalized_period_fourierBand_card (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ), 1 ≤ L → ∀ S : Finset (Grid 4),
      (∀ k ∈ S, ∀ j, |gridPoint (2 * Real.pi / L) k j| ≤ R) → L⁻¹ ^ 4 * (S.card : ℝ) ≤ B := by
  obtain ⟨B, hB, hBound⟩ := normalized_period_inverseBracketPow (n := 4) (d := 3) (by norm_num)
  let c := 1 + 4 * R ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨B.toReal * c ^ 3, by positivity, ?_⟩
  intro L hL S hS
  let w (k : Grid 4) := inverseBracketPow 3 (gridPoint (2 * Real.pi / L) k)
  have hLower (k : Grid 4) (hk : k ∈ S) : ENNReal.ofReal (c⁻¹ ^ 3) ≤ w k := by
    unfold w inverseBracketPow
    have hbr : bracketSq (gridPoint (2 * Real.pi / L) k) ≤ c := by
      unfold c bracketSq
      apply add_le_add_left
      calc
        _ ≤ ∑ _ : Fin 4, R ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS k hk j) 2
        _ = _ := by simp
    have hBrPos : 0 < bracketSq (gridPoint (2 * Real.pi / L) k) := by unfold bracketSq; positivity
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (inv_anti₀ hBrPos hbr) 3)
  have hFinite : (∑ k ∈ S, ENNReal.ofReal (c⁻¹ ^ 3)) ≤ ∑' k, w k :=
    (Finset.sum_le_sum hLower).trans (ENNReal.sum_le_tsum _)
  have h : ENNReal.ofReal (L⁻¹ ^ 4) * ∑ k ∈ S, ENNReal.ofReal (c⁻¹ ^ 3) ≤ B := by
    refine (mul_le_mul_left' hFinite _).trans ?_
    simpa only [w, sub_zero] using hBound L hL 0
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hB.ne] at h
  have hr : L⁻¹ ^ 4 * ((S.card : ℝ) * c⁻¹ ^ 3) ≤ B.toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
  have hm := mul_le_mul_of_nonneg_right hr (pow_nonneg hc.le 3)
  have hCancel : c⁻¹ ^ 3 * c ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  simpa only [mul_assoc, hCancel, mul_one] using hm

end PAM4D
