import Critical.AnnulusHeatUse

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

theorem motion_off (hk : k ≤ endIndex) (X : TangentV) (j : ℕ) :
    (b.motion hk X).off j ↔ ∀ i < k, level s N θ i < j := by
  classical
  constructor
  · intro h i hi
    let u : Fin k := ⟨i,hi⟩
    let h₁ : 0 < lattice N A θ k u := by exact_mod_cast (b.grids hk).positive u
    let h₂ : 0 < annulus N θ := (b.grids hk).annulus
    let e : Edge (lattice N A θ k) (annulus N θ) :=
      ⟨u,fun _ => ⟨0,h₁⟩,fun _ => (false,⟨0,h₂⟩)⟩
    apply h ((e,false),(e,true))
    exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  intro h i _
  exact h i.1.1.1 i.1.1.1.isLt

theorem motion_first (X : TangentV) (t : UnitTorus) (z : ℕ → Ω) :
    (b.motion (Nat.zero_le (endIndex)) X).perturb.raw t z = 0 := by
  let d := b.motion (Nat.zero_le (endIndex)) X
  have he : d.perturb.active t = ∅ := by
    refine Finset.ext fun i => ?_
    exact Fin.elim0 i.1.1.1
  unfold Tangent.Motion.raw
  change ∑ p ∈ d.perturb.active t, d.perturb.term t p z = 0
  rw [he,Finset.sum_empty]

theorem U_first (X : TangentV) (l : ℕ) :
    b.U (Nat.zero_le (endIndex)) X l = 0 := by
  let d := b.motion (Nat.zero_le (endIndex)) X
  funext z
  have he : d.perturb.average (d.offset : Measure UnitTorus) z = 0 := by
    unfold Tangent.Motion.average
    have hh : (fun t => d.perturb.raw t z) = fun _ => 0 :=
      funext fun t => b.motion_first X t z
    rw [hh,integral_zero]
  change Shot.factor A (r₀) w.2.1.2.1 X •
    ((h₀).jointRate (coord ((last)+1)) l z
      (d.perturb.average (d.offset : Measure UnitTorus) z)) = 0
  rw [he,map_zero,smul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
