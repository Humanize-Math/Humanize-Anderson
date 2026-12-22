import PaperAlignment.ShapeChordPolarMean
import Critical.TangentFourthLeadingNoise

/-! Fourth differences of the deterministic signed covariance have
size ε², even when the observation radius is much larger. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Filter MeasureTheory Set FixedMass PAM4D Modes TwoLoop.Return.Difference
open scoped Topology
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {ε σ B ℓ N : ℝ} {Q : KineticMatrix}
open Fourth (Estimate even)

theorem shifted_sharp (m : UnitTorusMollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ : ℝ} {Q : KineticMatrix},
      0 < ε → ε ≤ 1 → 0 < τ → matrixCube Q (1/8) →
      ModesAt m ε τ Q 0 1 → Estimate (shifted m ε τ Q) (B*ε^2) := by
  obtain ⟨M,hM,hu⟩ := Fourth.mode_fourth m
  refine ⟨20480*M,by positivity,?_⟩
  intro ε τ Q he hs ht hQ h
  have hc : Fourth.Control (mode m ε τ Q 0 1) (M*((0:ℝ)^2+|(1:ℝ)|) * ε^2) :=
    hu he hs ht hQ h
  rw [Fourth.shift_as_mode]
  refine (hc.estimate (Fourth.mode_even m ε τ Q 0 1)).weaken ?_
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),abs_one,zero_add,mul_one,← mul_assoc,le_refl]

theorem signed_sum (φ ψ : UnitTorusMollifier) (u ε τ : ℝ) (Q : KineticMatrix) :
    signedMode φ ψ u ε τ Q =
      (4*u-1) • shifted ψ ε τ Q + (4*u-3) • shifted φ ε τ Q +
      (4*(1-2*u)) • shifted (middle φ ψ) ε τ Q := rfl

theorem even_signed (φ ψ : UnitTorusMollifier) (u ε τ : ℝ) (Q : KineticMatrix) :
    even (signedMode φ ψ u ε τ Q) = signedMode φ ψ u ε τ Q := by
  rw [signed_sum,map_add,map_add,map_smul,map_smul,map_smul,
    Fourth.even_shifted,Fourth.even_shifted,Fourth.even_shifted]

theorem signed_sharp (φ ψ : UnitTorusMollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ u : ℝ} {Q : KineticMatrix},
      u ∈ Icc (0:ℝ) 1 → 0 < ε → ε ≤ 1 → 0 < τ → matrixCube Q (1/8) →
      ModesAt ψ ε τ Q 0 1 → ModesAt φ ε τ Q 0 1 →
      ModesAt (middle φ ψ) ε τ Q 0 1 →
      Estimate (signedMode φ ψ u ε τ Q) (B*ε^2) := by
  obtain ⟨A,hA,h₁⟩ := shifted_sharp ψ
  obtain ⟨B,hB,h₂⟩ := shifted_sharp φ
  obtain ⟨C,hC,h₃⟩ := shifted_sharp (middle φ ψ)
  refine ⟨3*A+3*B+4*C,by positivity,?_⟩
  intro ε τ u Q hu he hs ht hQ hψ hφ hm
  rw [signed_sum]
  have h := (((h₁ he hs ht hQ hψ).scale (4*u-1)).add
    ((h₂ he hs ht hQ hφ).scale (4*u-3))).add
    ((h₃ he hs ht hQ hm).scale (4*(1-2*u)))
  refine h.weaken ?_
  have h₄ : |4*u-1| ≤ 3 := by rw [abs_le];constructor <;> linarith only [hu.1,hu.2]
  have h₅ : |4*u-3| ≤ 3 := by rw [abs_le];constructor <;> linarith only [hu.1,hu.2]
  have h₆ : |4*(1-2*u)| ≤ 4 := by rw [abs_le];constructor <;> linarith only [hu.1,hu.2]
  linarith only [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ A*ε^2),
    mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ B*ε^2),
    mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ C*ε^2)]

end Critical.Shield.Method.Vary.ShapeGauges
end