import PaperAlignment.ShapeChordSignedBase

/-! Scale separation converts the deterministic ε² estimate into a
uniform gain by the square of the microscopic stretch. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Filter MeasureTheory Set FixedMass PAM4D Modes TwoLoop.Return.Difference
open Tangent.Radii Tangent.Origin
open scoped Topology
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {ε σ B ℓ N : ℝ} {Q : KineticMatrix}
open Fourth (Estimate even)

theorem signed_fourth (φ ψ : UnitTorusMollifier) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A θ L u : ℝ} {Q : KineticMatrix},
    Fit N A θ → u ∈ Icc (0:ℝ) 1 → A ≤ L → L ≤ A+1 → matrixCube Q (2/Real.sqrt N) →
    let σ := Tangent.Radii.radius N A θ 0
    Estimate (signedMode φ ψ u (Real.exp (-L)) (σ^2) Q) (σ^2*(D/root N^2)) := by
  obtain ⟨B,hB,h⟩ := signed_sharp φ ψ
  refine ⟨4*B+1,by positivity,?_⟩
  filter_upwards [eventual_modes ψ,eventual_modes φ,eventual_modes (middle φ ψ),
    grows.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (4096:ℝ)]
    with N h₁ h₂ h₃ hr hN
  intro A θ L u Q p hu hl ht hQ σ
  have hn := zero_lt_one.trans p.positive
  have hL := p.low.trans hl
  have hp := Real.exp_pos (-L)
  have he : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn.le.trans hL))
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have hσ : 0 < σ^2 := sq_pos_of_pos hs
  have hx : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hN])
  have hy : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hx])).mpr (by linarith only [hx])
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hy
  refine (h hu hp he hσ hh (h₁ hL hσ hQ) (h₂ hL hσ hQ) (h₃ hL hσ hQ)).weaken ?_
  have hi := zero_lt_one.trans_le hr
  have hz : root N / 2 ≤ σ / Real.exp (-L) := (p.stretch_range hl ht).1
  have h₀ := pow_le_pow_left₀ (by positivity : 0 ≤ root N / 2 * Real.exp (-L)) ((le_div_iff₀ hp).mp hz) 2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₀ hB,hσ]

end Critical.Shield.Method.Vary.ShapeGauges
end