import Critical.TransitArcLoopTiles
import Critical.TransitArcLoopRoute
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopRouteSquareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {V : Channels Ω}


open Feed (route route₄ variation)

theorem variation_scale (μ : Measure Ω) (s : ℝ) (V : Channels Ω) (k l j : I) :
    ‖variation μ (slots s V) k l j‖ = veil s k l j * ‖variation μ V k l j‖ := by
  simp only [variation,slots,marked_three,veil,shade,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (leg_pos _ _).le]
  ring

theorem route_scale (μ : Measure Ω) (s : ℝ) (V : Channels Ω) (k l j i : I) :
    ‖route₄ μ (slots s V) k l j i‖ = veil s k l j * shade s i * ‖route₄ μ V k l j i‖ ∧
    ‖route μ (slots s V) k l j i - route₄ μ (slots s V) k l j i‖ =
      veil s k l j * shade s i * ‖route μ V k l j i - route₄ μ V k l j i‖ := by
  simp only [route,route₄,slots,marked_source,marked_four,← mul_sub,veil,shade,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (leg_pos _ _).le]
  constructor <;> ring

variable (h : Pieces μ (anySlot (slots s V)) s D g H 1)
include h

theorem all_variation (k l j : I) :
    veil s k l j * ‖variation μ V k l j‖ ≤ D*g^2*H*s := by
  rw [← variation_scale]
  exact (h.third' _ _ _ ⟨l,k,rfl⟩ ⟨k,j,rfl⟩ ⟨j,l,rfl⟩).trans_eq (by rw [mul_one])

theorem all_routes (k l j i : I) :
    veil s k l j * shade s i * ‖route₄ μ V k l j i‖ ≤ D*g^3*H*s^2 ∧
    veil s k l j * shade s i * ‖route μ V k l j i - route₄ μ V k l j i‖ ≤ 8*D^2*g^3*H := by
  obtain ⟨h₀,h₁⟩ := route_scale μ s V k l j i
  rw [← h₀,← h₁]
  constructor
  · exact (h.fourth' _ _ _ _ ⟨k,l,rfl⟩ ⟨l,j,rfl⟩ ⟨j,i,rfl⟩ ⟨i,k,rfl⟩).trans_eq
      (by rw [mul_one])
  rw [route,product3]
  exact (h.other ⟨k,l,rfl⟩ ⟨l,j,rfl⟩ ⟨j,i,rfl⟩ ⟨i,k,rfl⟩).trans_eq (by rw [mul_one])

end Warm
end Critical.Tangent.Cubic
