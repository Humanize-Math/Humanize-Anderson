import Critical.WardKinetic

/-! Continuity of the ten measured differences on the original
noise space. The tolerances are simultaneous in all ten modes. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open TwoLoop.Return.Difference

theorem close_cosines {F : I → Ω → ℂ}
    (h : matrixCube Q (1/8)) (ht : 0 < τ) (hf : Summable (covariance φ i.ε)) (g q c : ℝ)
    (hc : ∀ l j, |cosine P F l j - cosine P (diagValue φ W i h τ g q c) l j| < a/2) :
    ∀ᶠ s in atTop, ∀ l j, |measuredMatrix P F l j-q*cosMatrix φ W i Q τ s l j| ≤ a := by
  refine eventually_all.mpr fun l => eventually_all.mpr fun j => ?_
  have hh := ((cosine_convergence φ W i h ht hf g q c l j).const_sub
    (measuredMatrix P F l j)).abs
  refine hh.eventually (ge_mem_nhds ?_)
  have ha := hc l j
  have hb := hc l l
  have hd := hc j j
  have hp : 0 < a := by linarith only [ha,abs_nonneg (cosine P F l j -
    cosine P (diagValue φ W i h τ g q c) l j)]
  simp only [measuredMatrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [hb,hp]
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp ha,abs_lt.mp hb,abs_lt.mp hd,hp]

end Critical.Trajectory.FirstContact.Outer
