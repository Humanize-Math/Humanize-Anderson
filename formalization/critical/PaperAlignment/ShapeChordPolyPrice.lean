import PaperAlignment.ShapeChordPolyGrid
import PaperAlignment.ShapeChordPolyMoment
import PaperAlignment.ShapeChordPolyBudget

/-! Uniform physical error price at the seven fixed mollifiers. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open TwoLoop.Return TwoLoop.Return.FinitePart
open Trajectory.FirstContact.Outer
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {Q : KineticMatrix} {L τ g c ℓ : ℝ}

theorem paid :
    ∀ᶠ ℓ in atTop, ∀ {L : ℝ}, ℓ^2 ≤ L → ∀ {Q : KineticMatrix} (hQ : matrixCube Q (1/8))
      {i : Cutoff}, i.ε = L⁻¹ → ∀ {τ g c : ℝ}, τ = (L⁻¹*ℓ)^2 →
      HasSum (lattice φ L⁻¹ τ Q) (sumZ φ L⁻¹ τ Q) →
      |τ*(c-1)| ≤ g^2*ℓ^23 → g^2*ℓ^48 ≤ 1 →
      |shapeVariance φ W i hQ τ g c -
        (g^2+(g^2)^2*sumZ φ L⁻¹ τ Q+4*Tangent.Origin.zeroWeight τ*g^2*shapeMass φ W i hQ τ g c)|
        ≤ 38*(g^2)^2/ℓ^2 := by
  obtain ⟨C,hC,hc⟩ := covariance_bound φ
  obtain ⟨_,_,hd⟩ := first_control φ
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop C] with ℓ hl hr hh L hL Q hQ i hi τ g c ht hz hm hg
  have he : 1 ≤ ℓ := by linarith only [hl]
  have hx := (le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)).trans hL
  have hp := (zero_lt_one.trans_le he).trans_le hx
  have ht' : 0 < τ := by rw [ht]; have := zero_lt_one.trans_le he; positivity
  have hu : τ ≤ 1 := by
    rw [ht]
    exact pow_le_one₀ (mul_nonneg (by positivity) (zero_le_one.trans he))
      ((inv_mul_le_iff₀ hp).mpr (by simpa using hx))
  obtain ⟨hf,hu'⟩ := hc (hl.trans hx) (hr.trans hx)
  have hs := (hd (hl.trans hx) (hr.trans hx) ht' hu hQ).1
  rw [← hi] at hf hs hz
  have hv := (shape_physical φ W i ht' hQ hf hs hz g c).2
  rw [hi] at hv
  refine hv.trans (tail_budget hp he ht ?_ ?_ hm hg)
  · exact tsum_nonneg (fun k => covariance_nn _ _ k)
  · exact hu'.trans (mul_le_mul_of_nonneg_left hh (by positivity))

end Critical.Shield.Method.Vary.ShapeGauges.Six
end