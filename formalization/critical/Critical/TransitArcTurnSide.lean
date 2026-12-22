import Critical.TransitArcTurnNear
import Critical.TransitArcTurnCost



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {U₀ V : Channels Ω}




variable {X Y : Tap → Slot Ω} {r C A ε σ N : ℝ}

local notation "R" => reach N
local notation "L" => massFactor (R)

structure Side (μ : Measure Ω) (X : Tap → Slot Ω) (s N σ : ℝ) : Prop where
  plain : Two s (reach N) (massFactor (reach N)) (raw₂ μ X)
  pair : Two s (reach N) (massFactor (reach N)*σ) (pulse₂ μ X)
  triple : Three s (reach N) (massFactor (reach N)*σ) (pulse₃ μ X)

theorem PointCosts.side
    (h : PointCosts μ X s (R) (L) (1/Real.sqrt N) (Feed.duoScale N σ))
    (hn : 1 ≤ N) (hr : 1 ≤ R) (hs : 0 ≤ σ) (ht : 0 < s) :
    Side μ X s N σ := by
  obtain ⟨h₁,h₂,h₃⟩ := window_scales hn hs
  have ha := zero_le_one.trans (reach_mass hr)
  refine ⟨fun p q => (h.second p q).raise ?_,fun p q => (h.second' p q).raise ?_,
    fun p q z => (h.third' p q z).raise ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha h₁) (by positivity)
  · rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ha) (by positivity)
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ ha) (by positivity)

structure SmallChange (μ : Measure Ω) (X Y : Tap → Slot Ω) (s N σ : ℝ) : Prop where
  plain : ∀ p q, ‖raw₂ μ Y (sample p) (sample q) - raw₂ μ X (sample p) (sample q)‖ ≤
    1/s^6*(1/N^10)^4
  pair : ∀ p q, ‖pulse₂ μ Y (sample p) (sample q) - pulse₂ μ X (sample p) (sample q)‖ ≤
    σ/s^6*(1/N^10)^4
  triple : ∀ p q z, ‖pulse₃ μ Y (sample p) (sample q) (sample z) -
    pulse₃ μ X (sample p) (sample q) (sample z)‖ ≤ σ/s^9*(1/N^10)^4

theorem SmallChange.boundary (h : SmallChange μ X Y s N σ)
    (hx : Side μ X s N σ) (hy : Side μ Y s N σ)
    (hl : Ledger N C) (hs : 0 < s) (hu : s ≤ 1) (hσ : 0 ≤ σ) :
    Boundary μ X Y s (1/N^9) σ := by
  have hh := reach_mass hl.wide
  have hN := zero_lt_one.trans_le hl.large
  have hp := le_mul_of_one_le_left hσ hh
  refine boundary_of_across (hl.space hs hu) (zero_le_one.trans hh)
    (by positivity) hσ (ledger_turn hl hs hu)
    (fun p q => ⟨hx.plain p q,hy.plain p q,(h.plain p q).trans ?_⟩)
    (fun p q => ⟨hx.pair p q,hy.pair p q,(h.pair p q).trans ?_⟩)
    (fun p q z => ⟨hx.triple p q z,hy.triple p q z,(h.triple p q z).trans ?_⟩)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by positivity)) (by positivity)
  all_goals exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity)) (by positivity)

end Warm
end Critical.Tangent.Cubic
