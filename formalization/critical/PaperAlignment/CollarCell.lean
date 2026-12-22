import Critical.CollarLayout
import Critical.ShortBlock

/-! The observable in the collar estimate is the sharp cell indicator. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology ShortTest.ShortAt
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {P : UnitTorusOperator} {q : Radius} {E : Set UnitTorus} {k : ℝ}

theorem cell_real (hE : MeasurableSet E) (f : UnitTorusL2) :
    cellProject E hE (unitTorusL2Conjugation f) = unitTorusL2Conjugation (cellProject E hE f) := by
  apply Lp.ext
  filter_upwards [cellProject_ae E hE (unitTorusL2Conjugation f),unitTorusL2Conjugation_coe f,
    unitTorusL2Conjugation_coe (cellProject E hE f),cellProject_ae E hE f] with x h₁ h₂ h₃ h₄
  by_cases hx : x ∈ E <;> simp [h₁,h₂,h₃,h₄,hx]

variable (p : Plateau P q E) (hE : MeasurableSet E)
include p

theorem Plateau.cell_bound (f : UnitTorusL2) : ‖P f‖ ≤ ‖cellProject E hE f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cellProject_ae E hE f,p.acts f] with x h₁ h₂
  rw [h₁,h₂]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.norm x)
  · rw [Set.indicator_of_not_mem hx,p.zero x hx,zero_mul]

theorem Plateau.exterior {x : UnitTorus} (hx : x ∉ E) : 8 < q x := by
  by_contra! h
  exact one_ne_zero ((p.top x h).symm.trans (p.zero x hx))

variable (s : Layout q k)
include s

theorem Layout.region_defect (z : UnitTorusDomain) :
    (cellProject E hE).adjoint ((z:UnitTorusL2)-(s.χ.cut z:UnitTorusL2)) =
      (z:UnitTorusL2)-(s.χ.cut z:UnitTorusL2) := by
  rw [cellProject_adjoint]
  apply Lp.ext
  filter_upwards [cellProject_ae E hE ((z:UnitTorusL2)-(s.χ.cut z:UnitTorusL2)),
    Lp.coeFn_sub (z:UnitTorusL2) (s.χ.cut z:UnitTorusL2),s.χ.ae z] with x h₁ h₂ h₃
  rw [h₁]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_not_mem hx,h₂,Pi.sub_apply,h₃,s.switch.2 x
      (by linarith only [p.exterior hx]),Complex.ofReal_one,one_mul,sub_self]

theorem Layout.region_cut (z : UnitTorusDomain) :
    (cellProject E hE).adjoint (s.θ.cut z) = (s.θ.cut z:UnitTorusL2) := by
  rw [cellProject_adjoint]
  apply Lp.ext
  filter_upwards [cellProject_ae E hE (s.θ.cut z),s.θ.ae z] with x h₁ h₂
  rw [h₁]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_not_mem hx,h₂,s.outer x (by linarith only [p.exterior hx]),
      Complex.ofReal_zero,zero_mul]

end Critical.Collar
