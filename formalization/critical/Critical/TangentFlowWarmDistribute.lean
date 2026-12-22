import Critical.TangentFlowWarmIntegral


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmDistributeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace KernelRow
variable {X : (E →L[ℂ] ℂ) → Random Ω} {Y Z W : Random Ω} {p q : ℝ≥0∞}
variable [IsFiniteMeasure μ] [ENNReal.HolderTriple q p 1] (h : KernelRow (E:=E) μ p X)
  (hp : 1 ≤ p) (hy : MemLp Y q μ)
include h hp hy

theorem two_rep : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => pair μ (X L) Y) :=
  ((h.combined hy).represent le_rfl).sub ((h.represent hp).right _)

theorem three_rep (hz : MemLp Z ∞ μ) : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => triple μ (X L) Y Z) := by
  have h₀ := h.represent hp
  have h₁ := (h.combined hy).represent le_rfl
  have h₂ := (h.times hz).represent hp
  have h₁₂ := ((h.combined hy).times hz).represent le_rfl
  exact (((h₁₂.sub (h₁.right _)).sub (h₂.right _)).sub
    (h₀.left _)).add (((h₀.left _).right _).right _)

theorem four_rep (hz : MemLp Z ∞ μ) (hw : MemLp W ∞ μ) :
    Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => fourth μ (X L) Y Z W) := by
  have h₀ := h.represent hp
  have h₁ := (h.combined hy).represent le_rfl
  have h₂ := (h.times hz).represent hp
  have h₃ := (h.times hw).represent hp
  have h₁₂ := ((h.combined hy).times hz).represent le_rfl
  have h₁₃ := ((h.combined hy).times hw).represent le_rfl
  have h₂₃ := ((h.times hz).times hw).represent hp
  have h₁₂₃ := (((h.combined hy).times hz).times hw).represent le_rfl
  unfold fourth
  refine Represent.sub (Represent.add ?_ (Represent.left ?_ 2)) ?_
  · exact ((((((h₁₂₃.sub (h₁₂.right _)).sub (h₁₃.right _)).sub
      (h₂₃.right _)).sub (h₀.left _)).sub (h₁.right _)).sub (h₂.right _)).sub (h₃.right _)
  · exact ((((((h₁.right _).right _).add ((h₂.right _).right _)).add
      ((h₃.right _).right _)).add ((h₀.left _).right _)).add
        ((h₀.left _).right _)).add ((h₀.left _).right _)
  · exact (((h₀.left _).right _).right _).right _

end KernelRow

end Warm

end Critical.Tangent.Cubic
