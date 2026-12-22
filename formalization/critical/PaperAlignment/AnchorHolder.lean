import PaperAlignment.AnchorInsertion
import FixedMass.CumulantIndependentSplit
import PAM4D.NumericalBandMoments

/-! A single marked entry requires exactly one tangent moment. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open scoped ENNReal
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {g H : ℝ} {n : ℕ}

theorem mixed_bound (X : I → Ω → ℂ) (B : I → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hX : ∀ i, AEStronglyMeasurable (X i) P)
    (hLp : ∀ i, eLpNorm (X i) (Fintype.card I) P ≤ ENNReal.ofReal (B i)) :
    ‖uvOrderedCumulant P X‖ ≤ cumulantWeightSum I * ∏ i, B i := by
  let Y i := (hX i).mk (X i)
  have he (i) : X i =ᵐ[P] Y i := (hX i).ae_eq_mk
  rw [uvOrderedCumulant_congr_all_ae X Y he]
  exact norm_uvOrderedCumulant_le_of_slotLpBounds Y (fun i => (hX i).measurable_mk)
    B hB (fun i => (eLpNorm_congr_ae (he i)).symm.le.trans (hLp i))

def slotPrice (n : ℕ) (g H : ℝ) :=
  ((n+1:ℕ):ℝ) * (cumulantWeightSum (Fin (n+1)) * (H*g^n))

theorem slotPrice_nonneg (hg : 0 ≤ g) (hh : 0 ≤ H) : 0 ≤ slotPrice n g H :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cumulantWeightSum_nonneg _)
    (mul_nonneg hh (pow_nonneg hg _)))

theorem marked_bound (V T : Kernel Ω) (hg : 0 ≤ g) (hh : 0 ≤ H)
    (hv : ∀ p, AEStronglyMeasurable (V p) P ∧
      eLpNorm (V p) ((n+1:ℕ):ℝ≥0∞) P ≤ ENNReal.ofReal g)
    (ht : ∀ p, AEStronglyMeasurable (T p) P ∧
      eLpNorm (T p) ((n+1:ℕ):ℝ≥0∞) P ≤ ENNReal.ofReal H)
    (z : Relative (n+1)) :
    ‖variation P V T z‖ ≤ slotPrice n g H := by
  unfold variation
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin (n+1)) : ‖uvOrderedCumulant P (update (V ∘ pairs z) i (T (pairs z i)))‖ ≤
      cumulantWeightSum (Fin (n+1)) * (H*g^n) := by
    let B (j : Fin (n+1)) := if j = i then H else g
    have hB (j) : 0 ≤ B j := by unfold B; split <;> assumption
    have he : ∏ j, B j = H*g^n := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hp : ∏ j ∈ Finset.univ.erase i, B j = ∏ _j ∈ Finset.univ.erase i, g :=
        Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
      rw [hp,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
      simp only [B,if_true]
    rw [← he]
    apply mixed_bound _ B hB
    · intro j
      by_cases hj : j = i
      · subst j; rw [update_self]; exact (ht _).1
      rw [update_of_ne hj]; exact (hv _).1
    · intro j
      rw [Fintype.card_fin]
      by_cases hj : j = i
      · subst j; rw [update_self,show B i = H from if_pos rfl]; exact (ht _).2
      rw [update_of_ne hj,show B j = g from if_neg hj]; exact (hv _).2
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [slotPrice])

end Critical.Tangent.Anchored
end
