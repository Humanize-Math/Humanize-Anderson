import Critical.LoopTransform

/-! Spectral weights of the variance and its central contraction. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}
open scoped ComplexConjugate
variable (ξ : X)

def spectrum (m : UnitTorusMollifier) (ξ : X) := ‖transform m ξ‖^2

theorem spectrum_range : 0 ≤ spectrum m ξ ∧ spectrum m ξ ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (transform_norm m ξ)⟩

theorem pair_spectrum : transform (pair m) ξ = (spectrum m ξ : ℂ) := by
  rw [pair_formula,spectrum,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,transform_conj,sq]

theorem blend_formula :
    transform (blend m) ξ = (((spectrum m ξ)^2+spectrum m ξ)/2 : ℝ) := by
  have he (x : X) : twisted (blend m) ξ x =
      (twisted (pair m) ξ x + twisted (pair (pair m)) ξ x) / 2 := by
    unfold twisted
    change ((((pair m).φ x + (pair (pair m)).φ x) / 2 : ℝ) : ℂ) * _ = _
    push_cast
    ring
  unfold transform
  simp_rw [he]
  rw [integral_div,integral_add (twisted_int _ _) (twisted_int _ _)]
  change (transform (pair m) ξ + transform (pair (pair m)) ξ) / 2 = _
  rw [pair_formula (pair m),pair_spectrum]
  push_cast
  ring

end Critical.TwoLoop.Return
