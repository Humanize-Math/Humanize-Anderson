import Critical.TransitArcLegNoise

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegUnitSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

theorem FourthLeg.fixed {ν : ProbabilityMeasure Ω} (v : E₀) (h : ‖v‖ ≤ A) :
    FourthLeg ν (fun _ => v) A := by
  have ha := (norm_nonneg _).trans h
  refine ⟨ha,measurable_const,sq_nonneg _,fun _ => sq_nonneg _,measurable_const,
    integrable_const _,?_⟩
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h 2) 2

theorem NoiseLeg.unit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover (Real.sqrt t)) (ht : 0 < t) (D κ : ℝ) :
    NoiseLeg W b (fun _ => e₀) (16*t) D κ := by
  have hu (i : Fin b.n) : ‖slice b i e₀‖ ≤ 16*t := by
    have hh := slice_unit b i (Real.sqrt_pos.mpr ht)
    rw [Real.sq_sqrt ht.le] at hh
    exact hh
  refine ⟨by positivity,fun i => FourthLeg.fixed _ (hu i),?_⟩
  intro i R _
  refine ⟨fun _ => slice b i e₀,measurable_const,FourthLeg.fixed _ (hu i),?_⟩
  rw [sub_self]
  exact FourthLeg.fixed (0:E₀) (by rw [norm_zero]; unfold clusterTail; positivity)

end Critical.LinearFlow.Meter
