import Critical.TangentFourthEven

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

open TwoLoop.Physical (bowl bowl_even bowl_zero)
open Tangent.Match (project)
variable {f g : I → ℝ} {a b k : I}



variable {m : UnitTorusMollifier} {γ : ℝ}

theorem shift_as_mode (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :
    shifted m ε τ Q = mode m ε τ Q 0 1 := by
  funext k
  simp [shifted,mode,covarianceJet]

theorem even_shifted (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :
    even (shifted m ε τ Q) = shifted m ε τ Q := by
  rw [shift_as_mode,even_mode]

theorem mode_formula (h : ModesAt m ε τ Q 1 0) :
    mode m ε τ Q γ 0 = γ^2 • mode m ε τ Q 1 0 := by
  funext k
  have hh := ((h.jet k).mul_left (γ^2)).tsum_eq
  unfold mode at hh ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← hh]
  refine tsum_congr fun j => ?_
  unfold covarianceJet
  ring

theorem leading_noise (m : UnitTorusMollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ : ℝ} {Q : KineticMatrix},
      0 < ε → ε ≤ 1 → 0 < τ → ε^2 ≤ τ → matrixCube Q (1/8) →
      ModesAt m ε τ Q 0 1 → Estimate (shifted m ε τ Q) (B*τ) := by
  obtain ⟨M,hM,hu⟩ := mode_fourth m
  refine ⟨20480*M,by positivity,?_⟩
  intro ε τ Q he hs ht hh hQ h
  have hc : Control (mode m ε τ Q 0 1) (M*((0:ℝ)^2+|(1:ℝ)|) * ε^2) := hu he hs ht hQ h
  rw [shift_as_mode]
  refine (hc.estimate (mode_even m ε τ Q 0 1)).weaken ?_
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),abs_one,zero_add,mul_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Critical.TwoLoop.Return.Difference.Fourth

