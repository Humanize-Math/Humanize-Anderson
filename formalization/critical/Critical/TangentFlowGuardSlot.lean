import Critical.TangentFlowGuardMoment


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Even
variable {X Y Z R : Slot Ω} {F : Set Ω} {B L : ℝ}

/-- The differential of a switching cell with both readings kept on the common
event. The unmarked difference is retained on the entire probability space. -/
def commonGap (F : Set Ω) (X Y : Slot Ω) : Slot Ω :=
  ⟨X.value-Y.value, F.indicator (X.tangent-Y.tangent)⟩

namespace Discard

def lost (F : Set Ω) (Y : Slot Ω) : Slot Ω := ⟨0,Fᶜ.indicator Y.tangent⟩

omit [MeasurableSpace Ω] in
theorem loss_eq (h : ∀ z ∉ F, X.tangent z = 0) :
    gapSlot X Y = gapSlot (commonGap F X Y) (lost F Y) := by
  simp only [gapSlot,commonGap,lost,sub_zero]
  congr 1
  funext z
  by_cases hz : z ∈ F
  · simp [Set.indicator,hz]
  simp [Set.indicator,hz,h z hz]

theorem lost_ok (h : Admissible μ Y) (hf : MeasurableSet F) : Admissible μ (lost F Y) :=
  ⟨MemLp.zero,h.finite.indicator hf.compl⟩

theorem common_ok (x : Admissible μ X) (y : Admissible μ Y) (hf : MeasurableSet F) :
    Admissible μ (commonGap F X Y) :=
  ⟨x.bounded.sub y.bounded,(x.finite.sub y.finite).indicator hf⟩

variable [IsProbabilityMeasure μ]

theorem d2_gap (x : Admissible μ X) (y : Admissible μ Y) (z : Admissible μ Z)
    (hf : MeasurableSet F) (hx : ∀ u ∉ F, X.tangent u = 0)
    (hl : Capped μ 1 (Fᶜ.indicator Y.tangent) L) (hb : 0 ≤ B)
    (hz : ∀ u, ‖Z.value u‖ ≤ B) :
    ‖d2 μ (gapSlot X Y) Z‖ ≤ ‖d2 μ (commonGap F X Y) Z‖ + 2*B*L := by
  rw [loss_eq hx,(common_ok x y hf).pair_sub (lost_ok y hf) z]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simpa [d2,lost,pair,avg] using pair_bound hl hb hz

theorem d3_gap (x : Admissible μ X) (y : Admissible μ Y) (z : Admissible μ Z)
    (r : Admissible μ R) (hf : MeasurableSet F) (hx : ∀ u ∉ F, X.tangent u = 0)
    (hl : Capped μ 1 (Fᶜ.indicator Y.tangent) L) (hb : 0 ≤ B)
    (hz : ∀ u, ‖Z.value u‖ ≤ B) (hr : ∀ u, ‖R.value u‖ ≤ B) :
    ‖d3 μ (gapSlot X Y) Z R‖ ≤ ‖d3 μ (commonGap F X Y) Z R‖ + 6*B^2*L := by
  rw [loss_eq hx,(common_ok x y hf).triple_sub (lost_ok y hf) z r]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simpa [d3,lost,triple,avg] using triple_bound hl hb hz hr

end Discard

end Critical.Tangent.Cubic
