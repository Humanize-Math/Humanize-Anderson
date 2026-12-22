import PaperAlignment.ShapeChordTightProject
import PaperAlignment.ShapeChordPolarMean

/-! The leading signed lattice sum has a uniform kinetic projection. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Filter MeasureTheory Set FixedMass PAM4D Modes TwoLoop.Return.Difference
open scoped Topology
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {ε σ B ℓ N : ℝ} {Q : KineticMatrix}

theorem signedMode_bound (φ ψ : UnitTorusMollifier) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ {L σ : ℝ} {Q : KineticMatrix} {u : ℝ},
    u ∈ Icc (0:ℝ) 1 → N ≤ L → Real.exp (-L) ≤ σ → σ ≤ Real.exp (-N) →
    (σ/Real.exp (-L))^8 ≤ Real.sqrt N → matrixCube Q (2/Real.sqrt N) →
    ‖Tangent.Match.project (signedMode φ ψ u (Real.exp (-L)) (σ^2) Q)‖ ≤ B := by
  obtain ⟨U,hU,hu⟩ := shape_shifted ψ
  obtain ⟨V,hV,hv⟩ := shape_shifted φ
  obtain ⟨W,hW,hw⟩ := shape_shifted (middle φ ψ)
  refine ⟨3*U+3*V+4*W,by positivity,?_⟩
  filter_upwards [hu,hv,hw] with N h₁ h₂ h₃
  intro L σ Q u ht hL hs hf hr hq
  let G (η) := shifted η (Real.exp (-L)) (σ^2) Q
  have he : signedMode φ ψ u (Real.exp (-L)) (σ^2) Q =
      (4*u-1) • G ψ + (4*u-3) • G φ + (4*(1-2*u)) • G (middle φ ψ) := rfl
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [ht.1,ht.2])
      (h₁ hL hs hf hr hq) (norm_nonneg _) (by norm_num)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [ht.1,ht.2])
      (h₂ hL hs hf hr hq) (norm_nonneg _) (by norm_num)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [ht.1,ht.2])
      (h₃ hL hs hf hr hq) (norm_nonneg _) (by norm_num)

end Critical.Shield.Method.Vary.ShapeGauges
end