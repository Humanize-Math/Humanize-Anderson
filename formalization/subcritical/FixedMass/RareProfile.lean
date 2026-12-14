import FixedMass.Flow

/-! Scalar consequences of the selected profile bounds in §§6–8. -/

namespace FixedMass

/-- At the rare-event exponent \(P=I(t)\), the profile cost bound gives
\(\|h\|_2\le\sqrt{1-\nu}\,S\). -/
theorem rareProfile_norm_le {strength t ν potentialNorm : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (ht : t ≤ 1)
    (hν : ν ≤ 1) (hcost : potentialNorm ^ 2 ≤
      2 * ldBudget strength ν t * varianceFlow strength t) :
    potentialNorm ≤ Real.sqrt (1 - ν) * Real.sqrt sobolevSq := by
  have hv : 0 < varianceFlow strength t :=
    div_pos (sq_pos_of_pos hstrength) (flowDenominator_pos hstrength hcrit ht)
  have hbudget : 2 * ldBudget strength ν t * varianceFlow strength t = (1 - ν) * sobolevSq := by
    rw [ldBudget]
    field_simp [hv.ne']
    ring
  have hS : 0 ≤ sobolevSq := by unfold sobolevSq; positivity
  have hroot : 0 ≤ Real.sqrt (1 - ν) * Real.sqrt sobolevSq := by positivity
  have hsq :
      (Real.sqrt (1 - ν) * Real.sqrt sobolevSq) ^ 2 = (1 - ν) * sobolevSq := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hν), Real.sq_sqrt hS]
  rw [hbudget, ← hsq] at hcost
  exact le_of_sq_le_sq hcost hroot

/-- Hölder and sharp Sobolev control the potential term in the quadratic
form of \(Q_h=D_0+L_b-h\). Here `grad` is the Dirichlet energy,
`l4Sq` is the squared \(L^4\) norm, and `added` is the nonnegative
quadratic form of \(L_b\). -/
theorem profile_form_coercivity {S κ normH l4Sq grad added potential : ℝ}
    (hκ : κ ≤ 1) (hL4 : 0 ≤ l4Sq) (hAdded : 0 ≤ added)
    (hSmall : normH ≤ (1 - κ) * S) (hHolder : |potential| ≤ normH * l4Sq)
    (hSobolev : S * l4Sq ≤ grad) :
    κ * grad + added ≤ grad + added - potential ∧
      κ * (grad + added) ≤ grad + added - potential := by
  have hPot : potential ≤ (1 - κ) * grad := calc
    potential ≤ |potential| := le_abs_self _
    _ ≤ normH * l4Sq := hHolder
    _ ≤ (1 - κ) * S * l4Sq := mul_le_mul_of_nonneg_right hSmall hL4
    _ = (1 - κ) * (S * l4Sq) := by ring
    _ ≤ (1 - κ) * grad := mul_le_mul_of_nonneg_left hSobolev (sub_nonneg.mpr hκ)
  constructor
  · nlinarith only [hPot]
  · nlinarith only [hPot, mul_nonneg (sub_nonneg.mpr hκ) hAdded]

/-- A solution satisfying the form inequality and the form Cauchy–Schwarz
bound has quadratic test no larger than that of the unmodified inverse. -/
theorem quadratic_test_le_inverse {pairing form inverseTest : ℝ}
    (hForm : 0 ≤ form) (hEnergy : form ≤ pairing) (hInverse : 0 ≤ inverseTest)
    (hCS : |pairing| ^ 2 ≤ inverseTest * form) :
    0 ≤ pairing ∧ pairing ≤ inverseTest := by
  have hp := hForm.trans hEnergy
  refine ⟨hp, ?_⟩
  rcases hp.eq_or_lt with he | hp
  · exact he.symm.le.trans hInverse
  · rw [abs_of_pos hp] at hCS
    have h := hCS.trans (mul_le_mul_of_nonneg_left hEnergy hInverse)
    rw [pow_two] at h
    exact le_of_mul_le_mul_right h hp

/-- The same argument for the free form bounds the perturbed inverse by
\(\kappa^{-1}K_b\) in each quadratic test. -/
theorem inverse_test_le_free {κ inverseTest freeEnergy freeInverse : ℝ}
    (hκ : 0 < κ) (hInv : 0 ≤ inverseTest) (hFreeInverse : 0 ≤ freeInverse)
    (hComparison : κ * freeEnergy ≤ inverseTest)
    (hCS : |inverseTest| ^ 2 ≤ freeInverse * freeEnergy) :
    inverseTest ≤ κ⁻¹ * freeInverse := by
  have hFree : freeEnergy ≤ κ⁻¹ * inverseTest := by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
    exact hComparison
  have hBound : |inverseTest| ^ 2 ≤ (κ⁻¹ * freeInverse) * inverseTest := by
    calc
      _ ≤ freeInverse * freeEnergy := hCS
      _ ≤ freeInverse * (κ⁻¹ * inverseTest) :=
        mul_le_mul_of_nonneg_left hFree hFreeInverse
      _ = _ := by ring
  exact (quadratic_test_le_inverse hInv le_rfl (by positivity) hBound).2

/-- The limiting local eigenvalue contradiction after the squared norm
identity \(1=\mu\|e\|_2^2\) has been established. -/
theorem rare_low_energy_impossible {κ μ J δ normSq : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hJ : μ ≤ J) (hnormSq : 0 ≤ normSq)
    (hNorm : 1 = μ * normSq) (hSmall : 6 * δ < κ / J)
    (hEnergy : κ * normSq ≤ 6 * δ) : False := by
  have hJpos := hμ.trans_le hJ
  have hOne : 1 ≤ J * normSq := hNorm.le.trans (mul_le_mul_of_nonneg_right hJ hnormSq)
  have hLower : κ / J ≤ κ * normSq := by
    rw [div_le_iff₀ hJpos]
    nlinarith only [mul_le_mul_of_nonneg_left hOne hκ.le]
  exact (not_lt_of_ge (hLower.trans hEnergy)) hSmall

/-- A strictly contracting linear profile estimate excludes a positive
limiting threshold in the rough-tail argument. -/
theorem positive_tail_contraction_impossible {C c v z : ℝ} (hz : 0 < z)
    (hSmall : C * Real.sqrt (2 * c * v) < 1) :
    ¬ z ≤ C * Real.sqrt (2 * c * v) * z := by
  have h := mul_lt_mul_of_pos_right hSmall hz
  rw [one_mul] at h
  exact not_le_of_gt h

end FixedMass
