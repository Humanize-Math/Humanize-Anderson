import Critical.AnnulusPowerStart

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highSequenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace Bounds16
variable (h : Bounds16 o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cum16 A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


def initial16 (D w : ℝ) := 2*D*w^4/start16^8

omit h in
theorem initial16_eq (D w : ℝ) : start16^8*initial16 D w = 2*D*w^4 := by
  have hp := start16_pos
  unfold initial16
  field_simp

theorem propagation (hK : 0 ≤ K) (hp : Prices16 o t n k p J K)
    (hs : (D₀)*(δ^16+K) + 65536*J^16*C*(T₀) ≤ ε^8)
    (hi : k+1+i < n) :
    mass16 (diff F (k+1+i)) ≤
      (start16*(999/1000)^i)^8 * initial16 (D₀) (W₀) +
      ε^8 * mass16 (F (k+1+i+1)) := by
  refine (h.late_estimate hK hp (by omega) hi).trans ?_
  rw [show k+1+i-k=i+1 by omega,base16,mul_add,add_assoc,←mul_assoc (D₀) (δ^16+K),←add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hs (mass16_nn _))
  have hd := h.scale_nn
  refine (mul_le_mul_of_nonneg_left (width16_geometric t i) hd).trans ?_
  rw [mul_pow start16, mul_right_comm (start16^8),initial16_eq]
  linarith only [show 0 ≤ D₀*((999/1000:ℝ)^i)^8*W₀^4 by positivity]

end Bounds16

end Critical.Shield.Spatial.Quartic
