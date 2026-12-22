import Critical.SpatialFourthDyadic

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthBoundProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))


open Method
open scoped ENNReal
namespace Fourth
local notation "V" => UnitTorusL2
local notation "α" => matrixHeat G hG

variable {L : ℝ}

theorem heated (m : Smooth s κ C) (hs : 0 < s) (h : ∀ x, W x s κ u ≤ s^2*A) :
    Cost (heat α (s^2) u) ((C*A)^2*‖u‖^2) := by
  have ht := sq_pos_of_pos hs
  have hc := m.nn
  have he : ∀ᵐ x ∂ν, ‖heat α (s^2) u x‖ ≤ C*A := by
    filter_upwards [value_ae hG ht u] with x hx
    rw [← hx]
    refine (m.observe hG ht le_rfl x u).trans ?_
    exact (mul_le_mul_of_nonneg_left (h x) (show 0 ≤ C/s^2 by positivity)).trans_eq (by field_simp; ring)
  exact (Cost.of_size he).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (heat_size α _ u) 2) (sq_nonneg _))

/-- The spatial fourth power is controlled using a single local length
for the function and its free generator. No pointwise assumptions on
the generator or on the function are needed. -/
theorem estimate (m : Smooth s κ C) (hs : 0 < s) (f : UnitTorusDomain)
    (hu : ∀ x, W x s κ f ≤ s^2*A)
    (hv : ∀ x, W x s κ ((α).D f) ≤ M)
    (hn : ‖(f:V)‖ ≤ L) (hd : s^2*‖(α).D f‖ ≤ L) :
    Cost (f:V) (4608*C^2*(A^2+M^2)*L^2) := by
  have ht := sq_pos_of_pos hs
  have he := (heated hG m hs hu).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _))
  have hg := (green_fourth hG m ht le_rfl hv).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
      (by positivity : 0 ≤ 16*(6*C*M)^2))
  rw [fundamental α ht f]
  exact (he.add hg).mono (by linarith only [sq_nonneg (C*A*L)])

end Fourth
end Critical.Shield.Spatial
