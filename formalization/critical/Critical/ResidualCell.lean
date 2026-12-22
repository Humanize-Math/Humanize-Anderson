import Critical.ResidualNoise
import Critical.ModulationCell

/-! A fourth density moment for the affected cells costs a
fourth root of their probability in quadratic units. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseCellTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 80000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Shield.Alarm Shield.Alarm.Mass Set Density
variable {w R : ℝ} {p₀ : Seed.Cover w} {F : Fin p₀.n → Set Ω}

private theorem toEnergy {d : UnitTorus → Ω → ℝ} (h : Density.Small P d A)
    (x : UnitTorus) : Modulation.Energy P (d x) A :=
  ⟨h.positive,h.nonneg x,h.meas.comp (measurable_const.prodMk measurable_id),h.int x,h.bound x⟩

theorem cell_covered (h : CellAction p₀ F T) (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ j, MeasurableSet (F j)) (he : ∀ j, (P : Measure Ω).real (F j) ≤ R)
    (hb : ∀ z, ‖T z‖ ≤ B) :
    Covered P T (B^2*9*Real.sqrt (Real.sqrt R)) := by
  let G := touched p₀ F
  have hh := cell_small p₀ F hw hu hr hf he B
  have hs := cell_small p₀ F hw hu hr hf he (B^2)
  have heq (x z) : cellWeight p₀ G B x z ^ 2 = cellWeight p₀ G (B^2) x z := by
    unfold cellWeight
    by_cases hz : z ∈ G (p₀.label x) <;> simp [hz]
  refine ⟨cellWeight p₀ G B,⟨by positivity,hh.meas,hh.nonneg,?_⟩,
    cell_bounds p₀ G h.meas hb (fun z j hz f => h.silent z j hz _ (slice_inside p₀ j f))⟩
  intro x
  have ht : (B^2*9*Real.sqrt (Real.sqrt R))^2 = (B^2)^2*81*Real.sqrt R := by
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)];ring
  change Modulation.Energy P (fun z => cellWeight p₀ G B x z ^ 2) _
  simp only [heq,ht]
  exact toEnergy hs x

end Residual

end Critical.Trajectory.FirstContact.Outer
