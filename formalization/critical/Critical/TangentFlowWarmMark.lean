import Critical.TangentFlowWarmDistribute


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem four_first (X Y Z W : Random Ω) : fourth μ X Y Z W = fourth μ Y X Z W := by
  unfold fourth
  rw [mul_comm X Y]
  ring

theorem four_mid (X Y Z W : Random Ω) : fourth μ X Y Z W = fourth μ X Z Y W := by
  unfold fourth
  rw [mul_right_comm X Y Z,mul_comm Y Z]
  ring

theorem four_last (X Y Z W : Random Ω) : fourth μ X Y Z W = fourth μ X Y W Z := by
  unfold fourth
  rw [mul_right_comm (X*Y) Z W,mul_right_comm Y Z W,mul_right_comm X Z W,mul_comm Z W]
  ring

theorem d4_swap (X Y Z W : Slot Ω) : d4 μ X Y Z W = d4 μ Y X Z W := by
  rw [d4,d4,four_first X.tangent,four_first X.value Y.tangent,four_first X.value Y.value,
    four_first X.value Y.value,add_comm (fourth μ Y.value X.tangent _ _)]

theorem d4_rotate (X Y Z W : Slot Ω) : d4 μ X Y Z W = d4 μ W X Y Z := by
  have ht (U V P Q : Random Ω) : fourth μ U V P Q = fourth μ Q U V P := by
    rw [four_last,four_mid U V Q,four_first U Q]
  rw [d4,d4,ht X.tangent,ht X.value Y.tangent,ht X.value Y.value,ht X.value Y.value]
  abel

structure Line (μ : Measure Ω) (X : (E →L[ℂ] ℂ) → Slot Ω) : Prop where
  top : KernelRow (E:=E) μ ∞ (fun L : (E →L[ℂ] ℂ) => (X L).value)
  one : KernelRow (E:=E) μ 1 (fun L : (E →L[ℂ] ℂ) => (X L).tangent)

namespace Line
variable {X : (E →L[ℂ] ℂ) → Slot Ω} {Y Z W : Slot Ω}
  (h : Line (E:=E) μ X) (hy : Admissible μ Y) (hz : Admissible μ Z) (hw : Admissible μ W)
include h hy

theorem mark₂ [IsFiniteMeasure μ] : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => d2 μ (X L) Y) :=
  (h.one.two_rep le_rfl hy.bounded).add (h.top.two_rep le_top
    (memLp_one_iff_integrable.mpr hy.finite))

include hz in
theorem mark₃ [IsFiniteMeasure μ] : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => d3 μ (X L) Y Z) := by
  have hc : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => triple μ (X L).value Y.value Z.tangent) := by
    simp_rw [triple_tail μ _ Y.value Z.tangent]
    exact h.top.three_rep le_top (memLp_one_iff_integrable.mpr hz.finite) hy.bounded
  exact ((h.one.three_rep le_rfl hy.bounded hz.bounded).add
    (h.top.three_rep le_top (memLp_one_iff_integrable.mpr hy.finite) hz.bounded)).add hc

include hz hw in
theorem mark₄ [IsFiniteMeasure μ] : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => d4 μ (X L) Y Z W) := by
  have hc : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => fourth μ (X L).value Y.value Z.tangent W.value) := by
    simp_rw [four_mid _ Y.value Z.tangent]
    exact h.top.four_rep le_top (memLp_one_iff_integrable.mpr hz.finite) hy.bounded hw.bounded
  have hd : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => fourth μ (X L).value Y.value Z.value W.tangent) := by
    simp_rw [four_last _ _ Z.value W.tangent,four_mid _ Y.value W.tangent]
    exact h.top.four_rep le_top (memLp_one_iff_integrable.mpr hw.finite) hy.bounded hz.bounded
  exact (((h.one.four_rep le_rfl hy.bounded hz.bounded hw.bounded).add
    (h.top.four_rep le_top (memLp_one_iff_integrable.mpr hy.finite) hz.bounded hw.bounded)).add hc).add hd

end Line

end Warm

end Critical.Tangent.Cubic
