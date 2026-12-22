import Critical.SpatialRestartFourthDiscount

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticCollapseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {X Y w δ L A K T R : ℝ}

def factor (A B C T R : ℝ) := 16*A^4*B + 8*C*(A^4*T*R+1) + 130*R

def basis (w δ K X : ℝ) := w^4 + (δ^4+K)*X

theorem basis_start (w δ : ℝ) (hK : 0 ≤ K) (hX : 0 ≤ X) :
    w^4 ≤ basis w δ K X :=
  le_add_of_nonneg_right (by positivity)

theorem basis_nn (w δ : ℝ) (hK : 0 ≤ K) (hX : 0 ≤ X) : 0 ≤ basis w δ K X :=
  (show 0 ≤ w ^ 4 by positivity).trans (basis_start w δ hK hX)

theorem factor_small (A : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    130 * R ≤ factor A B C T R := le_add_of_nonneg_left (by positivity)

theorem factor_nn (A : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ factor A B C T R := (by have := factor_small A hB hC hT hR; linarith)

theorem collapse (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hk : 1 ≤ D)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hY : Y ≤ R*w^4) (L A : ℝ) :
    8*(L*A)^4*D^4*(B*allowance w δ X) + 8*L^4*C*(A^4*T*Y + K*X) ≤
      factor A B C T R * (L*D)^4 * basis w δ K X := by
  let Z := basis w δ K X
  have hn : 0 ≤ Z := basis_nn _ _ hK hX
  have hh : allowance w δ X ≤ 2*Z := by
    have hl := mul_le_of_le_one_left (show 0 ≤ w^4 by positivity)
      (pow_le_one₀ hδ hu (n:=4))
    unfold allowance Z basis
    linarith only [hl,mul_nonneg (by positivity : 0 ≤ δ^4) hX,mul_nonneg hK hX]
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*(L*D)^4*A^4*B)
  have hc : A^4*T*Y + K*X ≤ (A^4*T*R+1)*Z := by
    have hy := hY.trans (mul_le_mul_of_nonneg_left (basis_start w δ hK hX) hR)
    have h' := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ A^4*T)
    unfold Z basis
    unfold basis at h'
    linarith only [h',show 0 ≤ w^4 by positivity,mul_nonneg (by positivity : 0 ≤ δ^4) hX]
  have h₂ := mul_le_mul_of_nonneg_left (hc.trans (le_mul_of_one_le_left
    (by positivity) (one_le_pow₀ hk (n:=4)))) (by positivity : 0 ≤ 8*L^4*C)
  have h₃ := mul_nonneg (by positivity : 0 ≤ 130*R*(L*D)^4) hn
  change _ ≤ factor A B C T R * (L*D)^4 * Z
  unfold factor
  linarith only [h₁,h₂,h₃]

end Critical.Shield.Spatial.Quartic
