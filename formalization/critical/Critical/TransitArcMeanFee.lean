import Critical.TransitArcMeanSignal
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanFeeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

variable {x : Coordinates.Kinetic} {M : ℝ}


local notation "mode" => torusOperatorMode 1
variable {U : (ℕ → Ω) → Op} {i j : Fin 4}


variable {H : ℝ} {S : Set (ℕ → Ω)} {k : Grid 4}


open TwoLoop.Return.Difference.Fourth (even even_apply)

theorem mean_cosine_loss {f g h : Grid 4 → ℝ}
    (h₁ : ∀ k, k = 0 ∨ Switched i j k → |f k - g k| ≤ A)
    (h₂ : |cosine (even g + h) i j| ≤ B) :
    |cosine (f + h) i j| ≤ 2*A+B := by
  have he : cosine (even g + h) i j = cosine (g+h) i j := by
    simp only [cosine,Pi.add_apply,even_apply,neg_zero,neg_neg]
    ring
  rw [he] at h₂
  have h₃ : |cosine (f+h) i j-cosine (g+h) i j| ≤ 2*A := by
    simp only [cosine,Pi.add_apply]
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
    have h₄ := abs_le.mp (h₁ 0 (Or.inl rfl))
    have h₅ := abs_le.mp (h₁ _ (Or.inr (Or.inl rfl)))
    have h₆ := abs_le.mp (h₁ _ (Or.inr (Or.inr rfl)))
    rw [abs_le]
    constructor <;> linarith only [h₄,h₅,h₆]
  exact le_trans (le_of_eq (congrArg (fun v : ℝ => |v|)
    (sub_add_cancel (cosine (f+h) i j) (cosine (g+h) i j)).symm))
    ((abs_add_le _ _).trans (add_le_add h₃ h₂))

theorem mean_loss_fee {δ : ℝ} (hd : δ < 1/200)
    (hn : 1 ≤ N) (hm : N ≤ H) (hh : 256 ≤ H)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (ha : A*H^32 ≤ 1) :
    2*(A*(σ*H^18))+N^(-(2*δ))*σ/8 ≤ N^(-(2*δ))*σ/4 := by
  have hp := zero_lt_one.trans_le hn
  have hpos := hp.trans_le hm
  have hu : N⁻¹ ≤ N^(-(2*δ)) := by
    have h₀ : (-1:ℝ) ≤ -(2*δ) := by linarith only [hd]
    have he := Real.rpow_le_rpow_of_exponent_le hn h₀
    rwa [Real.rpow_neg hp.le,Real.rpow_one] at he
  have he : 16*(A*H^18) ≤ N⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    have hH := hn.trans hm
    have h₀ : 16*N ≤ H^14 := by
      rw [show H^14 = H^13*H from pow_succ H 13]
      exact mul_le_mul (le_trans (by linarith only [hh] : (16:ℝ) ≤ H)
        (le_self_pow₀ hH (by decide : (13:ℕ) ≠ 0))) hm hp.le
        (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ A*H^18 by positivity)
    linarith only [h₁,ha]
  linarith only [mul_le_mul_of_nonneg_right (he.trans hu) hσ]

end Critical.LinearFlow.Meter
