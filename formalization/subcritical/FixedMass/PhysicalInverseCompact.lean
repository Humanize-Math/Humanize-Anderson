import FixedMass.PhysicalInverse
import PAM4D.UniformGridRiemann
import Mathlib.Analysis.Normed.Operator.Compact

/-! Compactness of the bare Green operator by physical Fourier cutoffs. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem frequency_sq_norm_le (x : Coordinates 4) : ‖x‖ ^ 2 ≤ squareSum x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (squareSum x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    have h := Finset.single_le_sum (f := fun i : Fin 4 => (x i) ^ 2)
      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, squareSum] using Real.sqrt_le_sqrt h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

def frequencyCutoff (n : ℕ) : Finset (Grid 4) :=
  gridFrequencyBox 4 (2 * Real.pi / 1) n

private theorem symbol_bound_outside_cutoff {m : ℝ} (hm : 0 < m) {n : ℕ}
    (hn : 1 ≤ n) {k : Grid 4} (hk : k ∉ frequencyCutoff n) :
    ‖torusFreeResolventSymbol 1 (m : ℂ) k‖ ≤ (n : ℝ)⁻¹ := by
  have hF : (n : ℝ) < ‖periodicFrequency 1 k‖ := by
    apply lt_of_not_ge
    intro h
    exact hk ((mem_gridFrequencyBox (by positivity) (Nat.cast_nonneg n)).2 h)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ 2 ≤ squareSum (periodicFrequency 1 k) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hF.le 2).trans (frequency_sq_norm_le _)
  have hLower : (n : ℝ) ≤ m + squareSum (periodicFrequency 1 k) := by nlinarith
  have hpos : 0 < m + squareSum (periodicFrequency 1 k) :=
    add_pos_of_pos_of_nonneg hm (squareSum_nonneg _)
  rw [torusFreeResolventSymbol, ← Complex.ofReal_add, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos]
  exact inv_anti₀ (by linarith) hLower

def bareGreenCutoff (m : ℝ) (n : ℕ) : UnitTorusOperator :=
  ∑ k ∈ frequencyCutoff n, torusFreeResolventSymbol 1 (m : ℂ) k •
    (innerSL ℂ (torusOperatorMode 1 k)).smulRight (torusOperatorMode 1 k)

private theorem bareGreenCutoff_repr (m : ℝ) (n : ℕ) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (bareGreenCutoff m n u) k =
      if k ∈ frequencyCutoff n then
        torusFreeResolventSymbol 1 (m : ℂ) k * (torusOperatorFourierBasis 1).repr u k
      else 0 := by
  classical
  let e := torusOperatorFourierBasis 1
  have hPair (j : Grid 4) : ⟪torusOperatorMode 1 j, u⟫_ℂ = e.repr u j := by
    simp only [e, HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply]
  have hBasis (j : Grid 4) :
      e.repr (torusOperatorMode 1 j) k = if k = j then 1 else 0 := by
    rw [show torusOperatorMode 1 j = e j by simp [e], HilbertBasis.repr_self, lp.coeFn_single,
      Pi.single_apply]
  change e.repr (bareGreenCutoff m n u) k = _
  simp only [bareGreenCutoff, ContinuousLinearMap.sum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases hk : k ∈ frequencyCutoff n
  · rw [if_pos hk, Finset.sum_eq_single_of_mem k hk]
    · simp [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul,
        Pi.smul_apply, hPair, hBasis, smul_eq_mul, e]
    · intro j hj hjk
      simp [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul,
        Pi.smul_apply, hPair, hBasis, smul_eq_mul, Ne.symm hjk]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hNe : k ≠ j := fun h => hk (h ▸ hj)
    simp [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul,
      Pi.smul_apply, hPair, hBasis, smul_eq_mul, hNe]

private theorem isCompactOperator_bareGreenCutoff (m : ℝ) (n : ℕ) :
    IsCompactOperator (bareGreenCutoff m n) := by
  have hId : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
    (isCompactOperator_iff_image_closedBall_subset_compact _ (by norm_num : (0 : ℝ) < 1)).2
      ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, by simp⟩
  have hTerm (k : Grid 4) :
      IsCompactOperator ((innerSL ℂ (torusOperatorMode 1 k)).smulRight (torusOperatorMode 1 k)) := by
    let up := (ContinuousLinearMap.id ℂ ℂ).smulRight (torusOperatorMode 1 k)
    exact (hId.comp_clm (innerSL ℂ (torusOperatorMode 1 k))).clm_comp up
  unfold bareGreenCutoff
  classical
  induction frequencyCutoff n using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (isCompactOperator_zero (M₁ := UnitTorusL2) (M₂ := UnitTorusL2))
  | @insert k s hk hs =>
      rw [Finset.sum_insert hk]
      exact ((hTerm k).smul (torusFreeResolventSymbol 1 (m : ℂ) k)).add hs

theorem bareGreenCutoff_error {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    ‖bareGreenCutoff m n - bareGreen m hm‖ ≤ (n : ℝ)⁻¹ := by
  classical
  let a (k : Grid 4) : ℂ :=
    if k ∈ frequencyCutoff n then 0 else -torusFreeResolventSymbol 1 (m : ℂ) k
  have hB : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hA (k : Grid 4) : ‖a k‖ ≤ (n : ℝ)⁻¹ := by
    by_cases hk : k ∈ frequencyCutoff n
    · simpa only [a, if_pos hk, norm_zero] using hB
    · simpa only [a, if_neg hk, norm_neg] using symbol_bound_outside_cutoff hm hn hk
  have hEq : bareGreenCutoff m n - bareGreen m hm = torusFourierMultiplier (L := 1) a hB hA := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, bareGreenCutoff_repr,
      torusFourierMultiplier_repr]
    have hG : (torusOperatorFourierBasis 1).repr (bareGreen m hm u) k =
        torusFreeResolventSymbol 1 (m : ℂ) k * (torusOperatorFourierBasis 1).repr u k :=
      torusFreeResolvent_repr _ _ _ _
    rw [hG]
    by_cases hk : k ∈ frequencyCutoff n <;> simp [a, hk]
  rw [hEq]
  exact torusFourierMultiplier_norm_le a hB hA

/-- The free (L^2) inverse is compact on the unit four-torus. -/
theorem isCompactOperator_bareGreen (m : ℝ) (hm : 0 < m) : IsCompactOperator (bareGreen m hm) := by
  apply isCompactOperator_of_tendsto (F := bareGreenCutoff m) (l := atTop)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn => bareGreenCutoff_error hm hn)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall (isCompactOperator_bareGreenCutoff m)

end FixedMass
