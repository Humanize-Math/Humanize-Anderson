import Critical.LoopMode
import Critical.TensorMatrix

/-! Return to the unscaled unit torus. Here k indexes physical
frequencies 2πk, and ε is the scale of the mollifier. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

def covariance (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) :=
  spectrum m (ε • periodicFrequency 1 k)

def lattice (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (k : Grid 4) :=
  let c := covariance m ε k
  2 * (c^2+c) * cutoffGreenSymbol τ (matrixSymbol Q k)^2

theorem rescale (L : ℝ) (k : Grid 4) :
    periodicFrequency L k = L⁻¹ • periodicFrequency 1 k := by
  ext i
  simp only [periodicFrequency,gridPoint,Pi.smul_apply,smul_eq_mul,div_one]
  ring

theorem level_scale (L : ℝ) (k : Grid 4) :
    level L k = L⁻¹^2 * massiveFrequency 1 k := by
  rw [level,rescale,squareSum_smul,massiveFrequency]
  simp only [inv_pow]
  ring

theorem scaled_response (hL : 0 < L) (ℓ : ℝ) (k : Grid 4) :
    L⁻¹^2 * response (level L k) (ℓ^2) =
      cutoffGreenSymbol ((L⁻¹*ℓ)^2) (matrixSymbol 1 k) := by
  rw [response,level_scale,matrixSymbol_one,cutoffGreenSymbol,freeHeatSymbol,
    show -(L⁻¹^2 * massiveFrequency 1 k) * ℓ^2 = -(L⁻¹*ℓ)^2 * massiveFrequency 1 k by ring]
  have hk := massiveFrequency_pos zero_lt_one k
  field_simp

theorem unit_series (hL : 0 < L) (hx : 8*m.radius ≤ L)
    (ht : 0 < ℓ) (hu : 2*ℓ^2 ≤ L^2) :
    HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) 1) (isotropic m L ℓ) := by
  refine (finite_series m hL hx ht hu).congr_fun fun k => ?_
  unfold summand lattice factor covariance
  rw [scaled_response hL,← rescale]

end Critical.TwoLoop.Return
