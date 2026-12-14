import FixedMass.MarkedKernelForm

/-! The finite-cutoff low-frequency identity used in §7.2. The
unbounded physical operators are applied on their common domain. -/

open scoped InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem screened_resolvent_low_identity {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (u : UnitTorusDomain) (F : UnitTorusL2)
    (hEq : screenedOperator m τ hm hτ U u = freeCorrection m τ hm hτ u + F) :
    let K := cutoffGreen m τ hm hτ
    let P := massiveHeat m τ hτ
    let V := effectivePotential K U
    let R := screenedInverse m τ hm hτ U
    (u : UnitTorusL2) = P u + (K * V * P) u + R F := by
  intro K P V R
  have hInvD := screenedInverse_isDomainInverse hm hτ hInv
  have hRU : R (screenedOperator m τ hm hτ U u) = (u : UnitTorusL2) := hInvD.inverse_apply u
  rw [hEq, map_add] at hRU
  have hR : R = K + K * V * K := screenedInverse_eq_cutoff_add_effective hm hτ hInv
  have hL : K * freeCorrection m τ hm hτ = P := cutoffGreen_comp_correction hm hτ
  have hProduct : R * freeCorrection m τ hm hτ = P + K * V * P := by
    rw [hR, add_mul, hL, mul_assoc (K * V), hL]
  have h := DFunLike.congr_fun hProduct (u : UnitTorusL2)
  exact hRU.symm.trans (congrArg (· + R F) h)

theorem screened_low_identity_of_later_solution {m τ b : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b) (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U - B) u = f) :
    let K := cutoffGreen m τ hm hτ
    let P := massiveHeat m τ hτ
    let V := effectivePotential K U
    let R := screenedInverse m τ hm hτ U
    (u : UnitTorusL2) = P u + (K * V * P) u + R (f - freeCorrection m b hm hb u - B u) := by
  apply screened_resolvent_low_identity hm hτ U hInv
  have h : bareDomainOperator m u + freeCorrection m b hm hb u - (U u - B u) = f := hEq
  change bareDomainOperator m u + freeCorrection m τ hm hτ u - U u =
    freeCorrection m τ hm hτ u + (f - freeCorrection m b hm hb u - B u)
  rw [← h]
  abel

end FixedMass
