import Critical.WardDominated
import Critical.LoopCosine

/-! The ten diagonal measurements are taken on the same
random operator as the scalar measurement. -/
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

def cosine (P : ProbabilityMeasure Ω) (F : I → Ω → ℂ) (l j : Fin 4) :=
  let d := Difference.direction l j
  let m := fun k => (∫ x, F k x ∂(P : Measure Ω)).re
  (m 0 - (m d + m (-d))/2) / Difference.unit

def measuredMatrix (P : ProbabilityMeasure Ω) (F : I → Ω → ℂ) : KineticMatrix :=
  Matrix.of (Critical.Coordinates.extract (cosine P F))

theorem cosine_value (h : matrixCube Q (1/8)) (ht : 0 < τ)
    (hf : Summable (covariance φ i.ε)) (g q c : ℝ) (l j : Fin 4) :
    cosine P (diagValue φ W i h τ g q c) l j =
      q * Difference.value φ i.ε τ Q l j := by
  let d := Difference.direction l j
  have hh := diag_mean φ W i h ht g q c
  have hr : HasSum (fun k => Difference.green Q τ k d * covariance φ i.ε k)
      (Difference.read φ i.ε τ Q d) :=
    (read_bound φ ht.le h hf le_rfl (direction_bound l j)).1.hasSum
  have he := (hh 0).sub (((hh d).add (hh (-d))).div_const 2)
  have he' : HasSum (fun k => q * (greenAt Q τ (k+0)*covariance φ i.ε k) -
      (q * (greenAt Q τ (k+d)*covariance φ i.ε k) +
       q * (greenAt Q τ (k+ -d)*covariance φ i.ε k))/2)
      (q * Difference.read φ i.ε τ Q d/2) := by
    refine ((hr.mul_left q).div_const 2).congr_fun fun k => ?_
    unfold Difference.green greenAt
    rw [add_zero,← sub_eq_add_neg]
    ring
  have hz := he.unique he'
  unfold cosine Difference.value
  dsimp only
  unfold d at hz
  rw [← mul_div_assoc,← div_div,← hz]
  ring

theorem cosine_convergence (h : matrixCube Q (1/8)) (ht : 0 < τ)
    (hf : Summable (covariance φ i.ε)) (g q c : ℝ) (l j : Fin 4) :
    Tendsto (fun s => q*cosMatrix φ W i Q τ s l j) atTop
      (𝓝 (measuredMatrix P (diagValue φ W i h τ g q c) l j)) := by
  have hh := (cosMatrix_limit φ W i ht.le h hf l j).const_mul q
  convert hh using 2
  simp only [measuredMatrix,Matrix.of_apply,Difference.tensor,Critical.Coordinates.extract,
    cosine_value φ W i h ht hf]
  split <;> ring

end Critical.Trajectory.FirstContact.Outer
