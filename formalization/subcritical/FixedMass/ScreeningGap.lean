import FixedMass.EffectiveFlow
import FixedMass.Screening

/-! Deterministic lower forms between consecutive modifications and
the globalization of the localized estimates in v9, §2.2. -/

open PAM4D
open scoped BigOperators InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem screenedOperator_re_inner_at_later_time {m τ σ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hτσ : τ ≤ σ) (U : UnitTorusOperator)
    (f : UnitTorusDomain) :
    (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re -
        (4 / τ ^ 2) * (σ - τ) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m σ hm (hτ.trans_le hτσ) U f⟫_ℂ).re := by
  let T := freeCorrection m τ hm hτ - freeCorrection m σ hm (hτ.trans_le hτσ)
  have hNorm : ‖T‖ ≤ (4 / τ ^ 2) * (σ - τ) := by
    change ‖freeCorrection m τ hm hτ - freeCorrection m σ hm (hτ.trans_le hτσ)‖ ≤ _
    have h := freeCorrection_norm_sub_le hm hτ le_rfl hτσ
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hτσ), neg_sub] at h
    exact h
  have hPair :
      (⟪(f : UnitTorusL2), T (f : UnitTorusL2)⟫_ℂ).re ≤
        (4 / τ ^ 2) * (σ - τ) * ‖(f : UnitTorusL2)‖ ^ 2 := by
    calc
      (⟪(f : UnitTorusL2), T (f : UnitTorusL2)⟫_ℂ).re ≤
          ‖(f : UnitTorusL2)‖ * ‖T (f : UnitTorusL2)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖(f : UnitTorusL2)‖ * (((4 / τ ^ 2) * (σ - τ)) * ‖(f : UnitTorusL2)‖) :=
        mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hDifference : screenedOperator m τ hm hτ U f =
      screenedOperator m σ hm (hτ.trans_le hτσ) U f + T (f : UnitTorusL2) := by
    change (bareDomainOperator m f + freeCorrection m τ hm hτ (f : UnitTorusL2)) -
        U (f : UnitTorusL2) =
      (bareDomainOperator m f + freeCorrection m σ hm (hτ.trans_le hτσ) (f : UnitTorusL2)) -
        U (f : UnitTorusL2) + (freeCorrection m τ hm hτ (f : UnitTorusL2) -
          freeCorrection m σ hm (hτ.trans_le hτσ) (f : UnitTorusL2))
    abel
  rw [hDifference, inner_add_right, Complex.add_re]
  linarith only [hPair]

/-- A post-modification gap (3\delta/\tau) yields the required
pre-modification gap (\delta/\sigma) until the next scale, as long as
the cutoff time grows by at most (1+\delta/2). -/
theorem screenedOperator_gap_between_scales {m τ σ δ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hτσ : τ ≤ σ) (hδ : 0 < δ)
    (hStep : σ ≤ (1 + δ / 2) * τ) (U : UnitTorusOperator)
    (hGap : ∀ f : UnitTorusDomain, (3 * δ / τ) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re)
    (f : UnitTorusDomain) :
    (δ / σ) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m σ hm (hτ.trans_le hτσ) U f⟫_ℂ).re := by
  have hSmall : (4 / τ ^ 2) * (σ - τ) ≤ 2 * δ / τ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hτ) hτ]
    have h := mul_le_mul_of_nonneg_right hStep hτ.le
    nlinarith only [h]
  have hDiv : δ / σ ≤ δ / τ :=
    div_le_div_of_nonneg_left hδ.le hτ hτσ
  have hComb : δ / σ ≤ 3 * δ / τ - (4 / τ ^ 2) * (σ - τ) := by
    linear_combination hDiv + hSmall
  calc
    _ ≤ (3 * δ / τ - (4 / τ ^ 2) * (σ - τ)) * ‖(f : UnitTorusL2)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hComb (sq_nonneg _)
    _ ≤ (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re -
        (4 / τ ^ 2) * (σ - τ) * ‖(f : UnitTorusL2)‖ ^ 2 := by
      rw [sub_mul]
      exact sub_le_sub_right (hGap f) _
    _ ≤ _ := screenedOperator_re_inner_at_later_time hm hτ hτσ U f

/-- Assemble the good and bad partition patches once the local form
and IMS error have been evaluated. The two alternatives give the same
lower bound (4\delta/\tau) on each localized test. -/
theorem gap_of_localized_forms {J : Type*} (patches : Finset J)
    (N Q δ τ : ℝ) (Nlocal Qbefore Qafter : J → ℝ)
    (hNorm : ∑ j ∈ patches, Nlocal j = N)
    (hIMS : (∑ j ∈ patches, Qafter j) - (δ / τ) * N ≤ Q)
    (hPre : ∀ j ∈ patches, (δ / τ) * Nlocal j ≤ Qbefore j)
    (hPatch : ∀ j ∈ patches, ((4 * δ / τ) * Nlocal j ≤ Qafter j) ∨
      (Qbefore j + (3 * δ / τ) * Nlocal j ≤ Qafter j)) :
    (3 * δ / τ) * N ≤ Q := by
  have hLoc : ∀ j ∈ patches, (4 * δ / τ) * Nlocal j ≤ Qafter j := by
    intro j hj
    rcases hPatch j hj with h | h
    · exact h
    · rw [show 4 * δ / τ = δ / τ + 3 * δ / τ by ring, add_mul]
      exact (add_le_add_right (hPre j hj) _).trans h
  have hSum := Finset.sum_le_sum hLoc
  rw [← Finset.mul_sum, hNorm] at hSum
  calc
    _ = (4 * δ / τ) * N - (δ / τ) * N := by ring
    _ ≤ _ := (sub_le_sub_right hSum _).trans hIMS

end FixedMass
