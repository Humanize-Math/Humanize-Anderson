import Critical.ClockTreePrice

/-! Linearity of the three observable projections on conserved frequency configurations. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


def LinearOn (H : (Legs → ℝ) → ℝ) :=
  ∀ (X Y Z : Legs → ℝ) (c d : ℝ), (∀ k, conserved k → X k = c*Y k + d*Z k) →
    H X = c*H Y + d*H Z

theorem linear_forward (k l : Grid 4) : LinearOn (fun X => forward X k l) := by
  intro X Y Z c d h
  simp only [forward,rotate,sym,fun m k l => h _ (neck_conserved m k l)]
  ring

theorem linear_side (k l : Grid 4) : LinearOn (fun X => side X k l) := by
  intro X Y Z c d h
  simp only [side,stripe,rotate,sym,fun m k l => h _ (neck_conserved m k l),
    fun k l => h _ (row_conserved k l),fun k l => h _ (col_conserved k l)]
  ring

theorem linear_turn (m k l : Grid 4) : LinearOn (fun X => turn X m k l) := by
  intro X Y Z c d h
  simp only [turn,rotate,sym,fun m k l => h _ (neck_conserved m k l)]
  ring

def amplified (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (k : Legs) :=
  Real.exp (-radiusTime x)*value μ V k/(radiusTime x*(PairHeat.charge μ V)^2)

variable {G : KineticMatrix} {H : (Legs → ℝ) → ℝ} {a₀ : ℝ} {m k l : Grid 4}

theorem projected_delta (hi : Inputs V D a x) (hx : x ≤ 0) (hp : 0 < PairHeat.charge μ V)
    (z : Record.Box) (hG : z.matrix = G) (hh : LinearOn H)
    (he : H (terms (massiveLeg G (radiusTime x))) = shape (massiveLeg G (radiusTime x)) m k a₀ l) :
    H (amplified μ V x) - model G (radiusTime x) m k a₀ l =
      Real.exp (-radiusTime x)/(radiusTime x*(PairHeat.charge μ V)^2) *
        H (evaluated x (Tree.delta μ V z x x)) +
      shape (legMass G (radiusTime x)) m k a₀ l := by
  have ht := Mass.pos x
  have e : H (amplified μ V x) =
      Real.exp (-radiusTime x)/(radiusTime x*(PairHeat.charge μ V)^2) *
        H (evaluated x (Tree.delta μ V z x x)) +
      Real.exp (-radiusTime x)*H (terms (massiveLeg G (radiusTime x))) := by
    apply hh
    intro i hi'
    rw [amplified,delta_read hi hx μ z i hi',hG]
    field_simp
    ring
  rw [e,he,← shape_leg]
  ring

theorem massive_even (G : KineticMatrix) (t : ℝ) (i : Grid 4) :
    massiveLeg G t (-i) = massiveLeg G t i := by rw [massiveLeg,massiveLeg,arg_neg]

end Triple
end Critical.TwoLoop.Physical.Character

