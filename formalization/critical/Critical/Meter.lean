import Critical.BandReturn
import Critical.TensorEndpoints

/-! Section 14. Restrict one actual insertion chain to the observation
radius. The two gaps, the effective potential, the damped operators and
the real-axis comparison all use the same path and kinetic matrix. -/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Filter Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}

def reference {N L : ℝ} (p : Record.Point N L) :=
  matrixHeat p.G (matrixCube_of_upper p.symm p.cube)

structure Meter (r : Rates s.budget) (i : ℕ) (b : Record.Band φ W (scale i) D r.t a) where
  m : ℕ
  rate : r.t/2 ≤ a
  budget : 3*D ≤ r.B
  size : 11 ≤ r.B
  distance : b.layers.Prefix (Real.exp (-5*(r.t*scale i))) m
    (D*Real.exp (-7*(r.t*scale i)/2))
  allowance : 2/(10*b.layers.δ)*(1+gapCost (10*b.layers.δ)) ≤ r.B
  matrix : matrixCube b.p.G ((10*b.layers.δ)/256)
  evolution : ∀ ω, ∃ h : Run b.layers.layer ω b.layers.k b.layers.D b.layers.δ b.layers.B,
    h.a = reference b.p ∧
    (h.t m ≤ (s.r i)^2 ∧ (s.r i)^2 ≤ (1+10*b.layers.δ/2)*h.t m) ∧
    (h.t b.layers.k ≤ (s.d i)^2 ∧ (s.d i)^2 ≤ (1+10*b.layers.δ/2)*h.t b.layers.k)

namespace Meter
variable {b : Record.Band φ W (scale i) D r.t a} (y : Meter r i b)

def left := b.atLayer y.m
def right (b : Record.Band φ W (scale i) D r.t a) := b.atLayer b.layers.k

theorem path (ω : Ω × ℝ) :
    Nonempty (TensorPath s i (reference b.p) (10*b.layers.δ)
      (y.left.A ω) ((right (b := b)).A ω)) := by
  obtain ⟨h,ha,hr,hd⟩ := y.evolution ω
  rw [← ha]
  exact ⟨⟨fun j => Screen.form ((b.atLayer j).A ω),h.t,b.layers.k,y.m,
    h.evolution,rfl,rfl,y.distance.stop,hr,hd⟩⟩

def ends : TensorEndpoints r i y.left (right (b := b)) :=
  TensorEndpoints.of_evolution _ _ (mul_pos (by norm_num) b.layers.aux.1)
    y.allowance (matrixHeat_near (matrixCube_of_upper b.p.symm b.p.cube)
      (mul_pos (by norm_num) b.layers.aux.1) y.matrix) y.path

def heat : b.Heat y.m (-Real.log (s.r i)) where
  symbol := reference b.p
  ref := b.p.kinetic
  principal := matrixKinetic_eq_heat (matrixCube_of_upper b.p.symm b.p.cube)
  G := y.ends.screened_measurable.choose
  measurable := y.ends.screened_measurable.choose_spec.1
  inverse ω := (y.ends.screened_measurable.choose_spec.2 ω).1

def source : Coupled Ω r i (b.p.law φ W) :=
  y.heat.coupled y.rate y.budget y.size y.distance

end Meter
end Critical.Readout
