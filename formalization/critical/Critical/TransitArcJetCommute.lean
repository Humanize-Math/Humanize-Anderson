import Critical.TransitArcJetForm
import Critical.TransitArcJetBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticCommInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {k ε L : ℝ} {p : Shape k} {u u₀ v v₀ : D₀}

theorem cutoff_pair (p : Shape k) (u v : D₀) (i j : Fin 4) :
    ⟪unitDomainDerivative i (p.cut u),unitDomainDerivative j v⟫_ℂ -
      ⟪unitDomainDerivative i u,unitDomainDerivative j (p.cut v)⟫_ℂ =
    ⟪jet p i (u:H),unitDomainDerivative j v⟫_ℂ -
      ⟪unitDomainDerivative i u,jet p j (v:H)⟫_ℂ := by
  rw [Shape.cut,unitDomainDerivative_unitDomainCutoff,unitDomainDerivative_unitDomainCutoff,
    inner_add_left,inner_add_right,
    torusMultiplication_symmetric (complexify p.θ) (fun _ => Complex.conj_ofReal _)
      (unitDomainDerivative i u) (unitDomainDerivative j v),add_sub_add_left_eq_sub]

theorem commute (x : State) (hk : 0 ≤ k)
    (hu : Flat p u₀ 1) (hv : Flat p v₀ 0)
    (hu' : ‖(u:H)-(u₀:H)‖ ≤ ε) (hv' : ‖(v:H)-(v₀:H)‖ ≤ ε)
    (h₁ : ‖torusFreeGenerator 1 u‖ ≤ L) (h₂ : ‖torusFreeGenerator 1 v‖ ≤ L) :
    ‖⟪kineticJet x (p.cut u),(v:H)⟫_ℂ - ⟪kineticJet x u,(p.cut v:H)⟫_ℂ‖ ≤
      32*‖kinetic x‖*L*k*ε := by
  have he := (norm_nonneg _).trans hu'
  have hl := (norm_nonneg _).trans h₁
  rw [kinetic_cross,kinetic_cross,←Finset.sum_sub_distrib]
  let r := ‖kinetic x‖*(k*ε*L+L*(k*ε))
  refine le_trans (b:=∑ _i : Fin 4, ∑ _j : Fin 4, r) ?_ ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [←mul_sub,cutoff_pair,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul (cube x le_rfl i j) ((norm_sub_le _ _).trans ?_)
      (norm_nonneg _) (norm_nonneg _)
    exact add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul (hu.small i hu' hk)
      ((norm_grad v j).trans h₂) (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul ((norm_grad u i).trans h₁)
        (hv.small j hv' hk) (norm_nonneg _) hl))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,r]
  exact le_of_eq (by ring)

end JetCut
end Gauge
end Critical.Shield.Method.Vary
