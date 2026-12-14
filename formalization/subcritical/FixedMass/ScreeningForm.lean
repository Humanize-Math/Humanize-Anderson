import FixedMass.MarkedKernelForm
import FixedMass.Screening

/-! The Rayleigh test of v9, §2.1, evaluated as a closed-form
Fourier energy rather than applying the unbounded inverse to a test. -/

open MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitTorusFourier (u : UnitTorusL2) (k : Grid 4) : ℂ :=
  (torusOperatorFourierBasis 1).repr u k

def HasFiniteTorusFormEnergy (u : UnitTorusL2) : Prop :=
  Summable (fun k : Grid 4 ↦ massiveFrequency 1 k * ‖unitTorusFourier u k‖ ^ 2)

def unitTorusFreeFormEnergy (m : ℝ) (u : UnitTorusL2) : ℝ :=
  ∑' k : Grid 4, massiveFrequency m k * ‖unitTorusFourier u k‖ ^ 2

def screenedFormEnergy (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (u : UnitTorusL2) : ℝ :=
  unitTorusFreeFormEnergy m u + (⟪u, (freeCorrection m τ hm hτ - U) u⟫_ℂ).re

private theorem domainEnergy_term (m : ℝ) (u : UnitTorusDomain) (k : Grid 4) :
    (⟪unitTorusFourier u k, unitTorusFourier (bareDomainOperator m u) k⟫_ℂ).re =
      massiveFrequency m k * ‖unitTorusFourier u k‖ ^ 2 := by
  have h := bareDomainOperator_repr m u k
  change unitTorusFourier (bareDomainOperator m u) k =
    (massiveFrequency m k : ℂ) * unitTorusFourier u k at h
  rw [h]
  change (⟪unitTorusFourier u k, (massiveFrequency m k : ℂ) • unitTorusFourier u k⟫_ℂ).re = _
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let z : ℂ := unitTorusFourier u k
  have hre := norm_sq_eq_re_inner (𝕜 := ℂ) z
  change ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re at hre
  change massiveFrequency m k * (⟪z, z⟫_ℂ).re = massiveFrequency m k * ‖z‖ ^ 2
  rw [← hre]

theorem finiteTorusFormEnergy_of_domain (u : UnitTorusDomain) :
    HasFiniteTorusFormEnergy u := by
  have h := Complex.reCLM.summable
    (lp.summable_inner ((torusOperatorFourierBasis 1).repr (u : UnitTorusL2))
      ((torusOperatorFourierBasis 1).repr (bareDomainOperator 1 u)))
  unfold HasFiniteTorusFormEnergy
  change Summable (fun k : Grid 4 ↦
    (⟪unitTorusFourier u k, unitTorusFourier (bareDomainOperator 1 u) k⟫_ℂ).re) at h
  rw [funext (domainEnergy_term 1 u)] at h
  exact h

theorem unitTorusFreeFormEnergy_on_domain (m : ℝ) (u : UnitTorusDomain) :
    unitTorusFreeFormEnergy m u = (⟪(u : UnitTorusL2), bareDomainOperator m u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (u : UnitTorusL2) (bareDomainOperator m u), lp.inner_eq_tsum]
  change (∑' k, massiveFrequency m k * ‖unitTorusFourier u k‖ ^ 2) =
    Complex.reCLM (∑' k, ⟪e (u : UnitTorusL2) k, e (bareDomainOperator m u) k⟫_ℂ)
  rw [Complex.reCLM.map_tsum (lp.summable_inner _ _)]
  exact tsum_congr fun k ↦ (domainEnergy_term m u k).symm

theorem screenedFormEnergy_on_domain {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (u : UnitTorusDomain) :
    screenedFormEnergy m τ hm hτ U u =
      (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ U u⟫_ℂ).re := by
  rw [screenedFormEnergy, unitTorusFreeFormEnergy_on_domain,
    ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  change _ = (⟪(u : UnitTorusL2),
    (bareDomainOperator m u + freeCorrection m τ hm hτ (u : UnitTorusL2)) -
      U (u : UnitTorusL2)⟫_ℂ).re
  rw [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  ring

end FixedMass
