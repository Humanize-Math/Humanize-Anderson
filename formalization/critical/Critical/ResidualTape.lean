import Critical.ResidualApart

/-! Compact splicing preserves independence with a margin for
the smoothing of every auxiliary noise in the prefix tape. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsTapeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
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
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield Shield.Method
variable {β S τ : ℝ} {s : Seed.Setup β}
  (m : Method s) (r₀ : Seed.Mesh s S τ) {j : ℕ}

theorem separate (hj : j < r₀.k) (hd : m.padding φ i r₀ j ≤ D) :
    SeparateTape (Seed.product P) (m.restoredTape W φ i r₀ j) D := by
  intro R x z hr hh he F G hf hg
  let A (x) := Metric.closedBall (x : UnitTorus) (12*R+R)
  let U (x) := Metric.closedBall (x : UnitTorus) (14*R)
  have hc (x) : IsCompact (A x) := Metric.isClosed_closedBall.isCompact
  have hp (x) : ∀ a ∈ A x, Metric.closedBall a (m.padding φ i r₀ j) ⊆ U x := by
    intro a ha b hb
    exact Metric.mem_closedBall.mpr ((dist_triangle b a x).trans
      ((add_le_add (Metric.mem_closedBall.mp hb) (Metric.mem_closedBall.mp ha)).trans
        (by linarith only [hd,hh])))
  have hs : Disjoint (U x) (U z) := by
    refine Set.disjoint_left.mpr fun t ht hu => ?_
    linarith only [Metric.mem_closedBall.mp ht,Metric.mem_closedBall.mp hu,dist_triangle x t z,
      dist_comm x t,hr,he]
  exact m.split_tape W φ i r₀ j hj (hc x) (hc z) (hp x) (hp z) hs
    (hf.comp (measurable_splice x (12*R) R)) (hg.comp (measurable_splice z (12*R) R))
    (fun _ _ h => congrArg F (splice_congr hr h))
    (fun _ _ h => congrArg G (splice_congr hr h))

end Residual

end Critical.Trajectory.FirstContact.Outer
