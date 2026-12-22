import Critical.ClockProfileEnergy
import Critical.WardReading

/-! The ten finite differences of the actual Fourier observables.
Taking the trace against the inverse principal matrix implements
the transformed kinetic projection without choosing a matrix square root. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
open TwoLoop.Return.Difference
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

def diff (f : Grid 4 → ℝ) (i j : Fin 4) :=
  let d := direction i j
  (f 0 - (f d + f (-d))/2) / unit

def matrix (f : Grid 4 → ℝ) : KineticMatrix :=
  Matrix.of (Critical.Coordinates.extract (diff f))

def trace (G : KineticMatrix) (f : Grid 4 → ℝ) :=
  (G⁻¹ * matrix f).trace / 4

theorem trace_eq (G : KineticMatrix) (f : Grid 4 → ℝ) :
    trace G f = (∑ i, ∑ j, G⁻¹ i j * Critical.Coordinates.extract (diff f) j i) / 4 := by
  simp only [trace,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,matrix,Matrix.of_apply]

theorem trace_add (G : KineticMatrix) (f g : Grid 4 → ℝ) :
    trace G (fun k => f k + g k) = trace G f + trace G g := by
  have he : matrix (fun k => f k+g k) = matrix f + matrix g := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.add_apply,Critical.Coordinates.extract,diff]
    split <;> ring
  rw [trace,he,mul_add,Matrix.trace_add,add_div]
  rfl

variable {F D : Grid 4 → ℝ → ℝ} {a d t : ℝ}

theorem trace_deriv (G : KineticMatrix) (h : ∀ k, HasDerivAt (F k) (D k t) t) :
    HasDerivAt (fun x => trace G (fun k => F k x)) (trace G (fun k => D k t)) t := by
  have hd (i j : Fin 4) : HasDerivAt (fun x => diff (fun k => F k x) i j)
      (diff (fun k => D k t) i j) t :=
    ((h 0).sub (((h (direction i j)).add (h (-(direction i j)))).div_const 2)).div_const unit
  have he (i j : Fin 4) : HasDerivAt
      (fun x => Critical.Coordinates.extract (diff (fun k => F k x)) i j)
      (Critical.Coordinates.extract (diff (fun k => D k t)) i j) t := by
    by_cases h : i = j
    · simp only [Critical.Coordinates.extract,if_pos h]; exact hd i i
    · simp only [Critical.Coordinates.extract,if_neg h]
      exact (((hd i j).sub (hd i i)).sub (hd j j)).div_const 2
  simp only [trace_eq]
  exact (HasDerivAt.sum (u := Finset.univ) (A := fun i x =>
      ∑ j, G⁻¹ i j * Critical.Coordinates.extract (diff (fun k => F k x)) j i)
    (fun i _ => HasDerivAt.sum (u := Finset.univ) (A := fun j x =>
      G⁻¹ i j * Critical.Coordinates.extract (diff (fun k => F k x)) j i)
      (fun j _ => (he j i).const_mul _))).div_const 4

theorem trace_cont (G : KineticMatrix) (h : ∀ k, ContinuousOn (F k) (Icc a d)) :
    ContinuousOn (fun x => trace G (fun k => F k x)) (Icc a d) := by
  have hd (i j : Fin 4) : ContinuousOn
      (fun x => diff (fun k => F k x) i j) (Icc a d) :=
    ((h 0).sub (((h (direction i j)).add (h (-(direction i j)))).div_const 2)).div_const unit
  have he (i j : Fin 4) : ContinuousOn
      (fun x => Critical.Coordinates.extract (diff (fun k => F k x)) i j) (Icc a d) := by
    by_cases h : i = j
    · simp only [Critical.Coordinates.extract,if_pos h]; exact hd i i
    · simp only [Critical.Coordinates.extract,if_neg h]
      exact (((hd i j).sub (hd i i)).sub (hd j j)).div_const 2
  simp only [trace_eq]
  exact (continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _
    (fun j _ => continuousOn_const.mul (he j i)))).div_const 4

end Critical.TwoLoop.Physical
