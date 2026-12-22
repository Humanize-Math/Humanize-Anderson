import Critical.TransitArcJetGate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {k ε L R B : ℝ} {u u₀ v v₀ : D₀}

theorem localized (D : UnitTorusOperator) (hε : ε ≤ L)
    (hu : ‖(u:H)‖ ≤ L) (hv : ‖(v:H)‖ ≤ L)
    (hu' : ‖(u:H)-(u₀:H)‖ ≤ ε) (hv' : ‖(v:H)-(v₀:H)‖ ≤ ε)
    (hz : ⟪(u₀:H),D (v₀:H)⟫_ℂ = 0) :
    ‖⟪(u:H),D (v:H)⟫_ℂ‖ ≤ 3*‖D‖*L*ε := by
  have he := (norm_nonneg _).trans hu'
  have hl := he.trans hε
  have h₀ : ‖(u₀:H)‖ ≤ L+L :=
    calc
      _ = ‖((u₀:H)-(u:H))+(u:H)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_sub_rev _ _).le.trans (hu'.trans hε)) hu)
  have hh : ⟪(u:H),D (v:H)⟫_ℂ =
      ⟪(u:H)-(u₀:H),D (v:H)⟫_ℂ + ⟪(u₀:H),D ((v:H)-(v₀:H))⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,hz,sub_zero,sub_add_cancel]
  rw [hh]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hu'
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      (norm_nonneg _) he))
    ((norm_inner_le_norm _ _).trans (mul_le_mul h₀
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _)))
      (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

theorem pair {a b : UnitTorus} (x : State) (D : UnitTorusOperator)
    (hR : 0 < R) (hd : 257*R < dist a b) (d : Rings.Gate a (2*R) B)
    (hl : 1 ≤ L) (hk : d.k ≤ L) (hε : ε ≤ L)
    (hu : Screen.Supported u₀ (testing R a)) (hv : Screen.Supported v₀ (testing R b))
    (hu' : ‖(u:H)-(u₀:H)‖ ≤ ε) (hv' : ‖(v:H)-(v₀:H)‖ ≤ ε)
    (h₁ : ‖torusFreeGenerator 1 u‖ ≤ L) (h₂ : ‖torusFreeGenerator 1 v‖ ≤ L)
    (h₃ : ‖(u:H)‖ ≤ L) (h₄ : ‖(v:H)‖ ≤ L)
    (hz : ⟪(u₀:H),D (v₀:H)⟫_ℂ = 0) :
    ‖-⟪(u:H),kineticJet x v + D (v:H)⟫_ℂ‖ ≤
      40*L^2*ε*(‖kinetic x‖+‖D‖) := by
  have he := (norm_nonneg _).trans hu'
  have hp := he.trans hε
  have h₀ : 8+32*d.k ≤ 40*L := by linarith only [hk,hl]
  have ha := distant x hR hd d hu hv hu' hv' h₁ h₂
  have hb := localized D hε h₃ h₄ hu' hv' hz
  rw [norm_neg,inner_add_right]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [mul_add _ ‖kinetic x‖]
  refine add_le_add ?_ ?_
  · refine le_trans (b:=40*L*‖kinetic x‖*L*ε) ?_ (le_of_eq (by ring))
    gcongr
  refine le_trans (b:=40*L*‖D‖*L*ε) ?_ (le_of_eq (by ring))
  gcongr
  linarith only [hl]

end JetCut
end Gauge
end Critical.Shield.Method.Vary
