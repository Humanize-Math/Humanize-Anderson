import Critical.TransitArcOriginPair
import Critical.TangentFlowSpaceCharge

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Tap → Slot Ω} {s r b C K γ D A σ : ℝ}

/-- The two estimates concern the difference at the same two spatial points. -/
structure SparseGap (μ : Measure Ω) (U V : Tap → Slot Ω) (s A σ b C γ : ℝ) : Prop where
  point : ∀ p : Ends, ‖spatialMean μ V p - spatialMean μ U p‖ ≤ σ*Real.exp (-b*A)/s^3
  tail : ∀ p : Ends, A^2*Real.sqrt s ≤ dist p.1 p.2 →
    ‖spatialMean μ V p - spatialMean μ U p‖ ≤
      σ*Real.exp (C*A)/s^3 * Real.exp (-(γ*(dist p.1 p.2/Real.sqrt s))) +
      σ*Real.exp (-b*A)/s^3 * s^20

theorem SparseGap.charge (h : SparseGap μ U V s A σ b C γ)
    (hc : CellBudget s (A^2) K) (hσ : 0 ≤ σ)
    (hp : (C+b)*A+2 ≤ γ*A^2) (hq : 2 ≤ γ*A^2) :
    jumpCharge μ U V s ≤ overhead K (A^2)*(σ*Real.exp (-b*A)) := by
  let f := fun l : Tap => avg μ (V l).tangent - avg μ (U l).tangent
  have he : σ*Real.exp (C*A)/s^3 ≤ σ*Real.exp (-b*A)/s^3 * Real.exp (γ*A^2-2) := by
    rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp])) hσ)
      (pow_nonneg hc.positive.le 3)
  have ho : One s (A^2) (σ*Real.exp (-b*A)) f :=
    fun p => Near.combine hc.positive hc.large (h.point p) (h.tail p) he hq
  exact ho.weighted hc

end Critical.Tangent.Cubic.Warm
