import FixedMass.ScreenedInverse
import FixedMass.Algebra

/-! Remove the bounded free correction at the final scale on the
common physical operator domain, v9, §9.3. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem domainInverse_of_sub_square {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {R B W : UnitTorusOperator} (hR : IsDomainInverse A R)
    (hWleft : W * (1 - B * R * B) = 1) (hWright : (1 - B * R * B) * W = 1) :
    IsDomainInverse (A - (B * B).toLinearMap.comp UnitTorusDomain.subtype)
      (R + R * B * W * B * R) := by
  let F : UnitTorusOperator := 1 + B * W * B * R
  let T : UnitTorusOperator := 1 - B * B * R
  have hFT : F * T = 1 := (woodbury_right_factor hWleft hWright).1
  have hTF : T * F = 1 := (woodbury_right_factor hWleft hWright).2
  have he : R + R * B * W * B * R = R * F := by dsimp [F]; noncomm_ring
  rw [he]
  refine ⟨fun f ↦ hR.inDomain (F f), ?_, ?_⟩
  · intro f
    change A ⟨R (F f), hR.inDomain (F f)⟩ - B (B (R (F f))) = f
    rw [hR.apply_inverse (F f)]
    exact DFunLike.congr_fun hTF f
  · intro f
    have h : A f - B (B (f : UnitTorusL2)) = T (A f) := by
      change A f - B (B (f : UnitTorusL2)) = A f - B (B (R (A f)))
      rw [hR.inverse_apply f]
    change R (F (A f - B (B (f : UnitTorusL2)))) = (f : UnitTorusL2)
    rw [h, show F (T (A f)) = A f from DFunLike.congr_fun hFT _, hR.inverse_apply f]

def unScreenedOperator (m : ℝ) (U : UnitTorusOperator) : UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  bareDomainOperator m - U.toLinearMap.comp UnitTorusDomain.subtype

def unScreenedInverse (R B : UnitTorusOperator) : UnitTorusOperator :=
  R + R * B * Ring.inverse (1 - B * R * B) * B * R

theorem unScreenedInverse_isDomainInverse {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U B : UnitTorusOperator) (hB : B * B = freeCorrection m τ hm hτ)
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hSmall : ‖B * screenedInverse m τ hm hτ U * B‖ < 1) :
    IsDomainInverse (unScreenedOperator m U)
      (unScreenedInverse (screenedInverse m τ hm hτ U) B) := by
  let R := screenedInverse m τ hm hτ U
  let T : UnitTorusOperator := 1 - B * R * B
  have hUnit : IsUnit T := isUnit_one_sub_of_norm_lt_one hSmall
  have hR := screenedInverse_isDomainInverse hm hτ hU
  have hEq : screenedOperator m τ hm hτ U - (B * B).toLinearMap.comp UnitTorusDomain.subtype =
      unScreenedOperator m U := by
    ext f : 1
    change (bareDomainOperator m f + freeCorrection m τ hm hτ (f : UnitTorusL2)) -
      U (f : UnitTorusL2) - (B * B) (f : UnitTorusL2) =
        bareDomainOperator m f - U (f : UnitTorusL2)
    rw [hB]
    abel
  rw [← hEq]
  exact domainInverse_of_sub_square hR (Ring.inverse_mul_cancel _ hUnit) (Ring.mul_inverse_cancel _ hUnit)

theorem norm_ringInverse_one_sub_le {T : UnitTorusOperator} (ht : ‖T‖ < 1) :
    ‖Ring.inverse (1 - T)‖ ≤ (1 - ‖T‖)⁻¹ := by
  let W := Ring.inverse (1 - T)
  have hUnit : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one ht
  have h : W = 1 + T * W := by
    have h' := Ring.mul_inverse_cancel _ hUnit
    change (1 - T) * W = 1 at h'
    rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at h'
  have hN : ‖W‖ ≤ 1 + ‖T‖ * ‖W‖ := by
    calc
      _ = ‖1 + T * W‖ := congrArg norm h
      _ ≤ ‖(1 : UnitTorusOperator)‖ + ‖T * W‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
  change ‖W‖ ≤ (1 - ‖T‖)⁻¹
  rw [← one_div, le_div_iff₀ (sub_pos.mpr ht)]
  nlinarith only [hN]

end FixedMass
