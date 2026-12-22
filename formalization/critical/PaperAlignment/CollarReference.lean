import PaperAlignment.CollarRegion
import PaperAlignment.UnitJoint
import PaperAlignment.UnitScalar

/-! The reference resolvent at the refreshed sample is independent
of both the cell and its displacement. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

def anchorR (c : Sample Z) (ω : Z) (r : ℝ) (W : UnitTorusOperator) :=
  scaled c ω 0 1 1 r W 0

theorem anchorR_spec (hr : 0 < r) (hs : 0 < σ) (hW : Dissipative W σ) :
    IsDomainInverse (add ((r:ℂ) • c.A ω) W) (anchorR c ω r W) ∧
      ‖anchorR c ω r W‖ ≤ σ⁻¹ := by
  have he : pencil c ω 0 ((1:ℝ)/1) 0 ((0:ℝ):ℂ) = c.A ω := by
    ext z : 1
    simp [pencil,bare_cell_base,LocalAverage.shift]
  have h := scaled_spec (b:=c) (ω:=ω) (P:=0) (x:=0) hr zero_lt_one zero_lt_one hs hW
  rw [he] at h
  exact h

def local_size (c : Sample Z) (ω : Z) (E : Set UnitTorus) (hE : MeasurableSet E)
    (t r : ℝ) (W : UnitTorusOperator) (f : UnitTorusL2) :=
  amplitude (cellProject E hE) W (t/r) (anchorR c ω r W f) f

def price (D : ℝ) :=
  120*((D+3)+2)^2 * Frame.cost (D+3) (Real.sqrt (1+2*D)) ^ 2

theorem displacement_small (ht : 0 < t) (hg : 0 < g) (hg' : g ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ x*(g/t) ∧ t*(x*(g/t)) ≤ 1 := by
  refine ⟨mul_nonneg hx.1 (div_nonneg hg.le ht.le),?_⟩
  rw [show t*(x*(g/t)) = x*g by field_simp]
  exact (mul_le_of_le_one_left hg.le hx.2).trans hg'

#print axioms anchorR_spec
end Critical.Collar.Units
