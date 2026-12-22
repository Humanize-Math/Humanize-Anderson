import Critical.OriginCross

/-! On every safe tape the physical potential is split into its mass,
its linear Gaussian part, and the sum of all earlier insertions. The
same decomposition holds for its derivative. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


theorem multiplication_one (r : ℝ) :
    multiplication (r • (1:Field)) = (r:ℂ) • (1:UnitTorusOperator) := by
  have he : r • (1:Field) = ContinuousMap.const UnitTorus (r:ℂ) := by
    refine ContinuousMap.ext fun x => ?_
    simp only [ContinuousMap.smul_apply,ContinuousMap.const_apply,
      ContinuousMap.one_apply,Complex.real_smul,mul_one]
  rw [he]
  exact torusMultiplication_const (r:ℂ)

namespace Room
variable (h : s.Room w)

def roughAt (z : ℕ → Ω) := -multiplication (h.raw z)
def roughJet (v : Input) (z : ℕ → Ω) := -multiplication (h.rawJet v s.surface z)

def earlier (j : ℕ) (z : ℕ → Ω) :=
  ∑ l ∈ Finset.range j, s.update l (h.mask l z)

def earlierJet (j : ℕ) (v : Input) (z : ℕ → Ω) :=
  ∑ l ∈ Finset.range j, s.update l (h.maskRate l z v (h.jet v s.surface l z))

theorem split_potential (j : ℕ) (z : ℕ → Ω) (hz : h.Dry z) :
    s.potentialAt j w z =
      ((w.2.1.1-1:ℝ):ℂ) • 1 + h.earlier j z + h.roughAt z := by
  induction j with
  | zero =>
    rw [h.dry_value hz,bare,map_sub,multiplication_one,earlier,Finset.range_zero,
      Finset.sum_empty,add_zero,roughAt,sub_eq_add_neg]
  | succ j ih =>
    rw [h.evolve,ih]
    unfold earlier
    rw [Finset.sum_range_succ]
    abel

theorem split_derivative (j : ℕ) (v : Input) (z : ℕ → Ω) :
    h.jet v s.surface j z =
      (v.2.1.1:ℂ) • 1 + (h.roughJet v z + h.earlierJet j v z) := by
  induction j with
  | zero =>
    rw [jet,velocity,initialJet,map_sub,multiplication_one,earlierJet,Finset.range_zero,
      Finset.sum_empty,add_zero,roughJet,sub_eq_add_neg]
  | succ j ih =>
    rw [show h.jet v s.surface (j+1) z = h.jet v s.surface j z +
      s.update j (h.maskRate j z v (h.jet v s.surface j z)) by rfl]
    conv_lhs => lhs;rw [ih]
    unfold earlierJet
    rw [Finset.sum_range_succ]
    abel

theorem split_field {y : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) (hz : z ∈ h.safe j) :
    let t := h.contact hj hy
    t.field z + h.roughAt z =
      -(((w.2.1.1-1:ℝ):ℂ) • 1 + h.earlier j z) + t.b.V z * t.G z * t.b.V z := by
  intro t
  have he : t.b.V z = s.potentialAt j w z := (h.potential j z).symm
  rw [Contact.field,he,h.split_potential j z (h.safe_good hz).1]
  abel

end Room
end Gauge
end Critical.Shield.Method.Vary
