import Critical.TangentThermalGateView
import Critical.AnnulusFrozenHit
import Critical.AnnulusFrozenSegment
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFreshSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

open Even.Pieces
variable {D : ℕ}

theorem hits_measured (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ) (x : UnitTorus) :
    Measurable (d.hitSum hk X i D x) := by
  let V := (d.motion hk X).perturb
  let Z (p) (q : (ℕ → Ω) × UnitTorus) := V.term q.2 p q.1
  have hm (p) : StronglyMeasurable (Z p) :=
    measured_term W (d.motion hk X).measures ((d.pairs hk).stencil (endLevel)) p
  have he : StronglyMeasurable (fun q : (ℕ → Ω) × UnitTorus =>
      ∑ p ∈ d.batch hk i, hits D x q.2 p * ‖Z p q‖) := by
    exact Finset.stronglyMeasurable_sum _ fun p _ =>
      ((hits_meas D x p).comp measurable_snd).stronglyMeasurable.mul (hm p).norm
  exact he.integral_prod_right'.measurable

private theorem upper_cell {I : Type} (S : Finset I) (F : I → ℝ) :
    ∃ ρ : ℝ, ∀ e ∈ S, F e ≤ ρ := by
  obtain ⟨ρ,hρ⟩ := (S.finite_toSet.image F).bddAbove
  exact ⟨ρ,fun e he => hρ (Set.mem_image_of_mem F he)⟩

theorem hits_bound (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (x : UnitTorus)
    (hA : Price A D 16) (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hcal : d.Certified) (hh : 0 ≤ H)
    (hr : ∀ l, i ≤ l → l < k → ∀ t, Bound ν₀ 128 ((d.walk X k l).read t) H) :
    Bound ν₀ 128 (d.hitSum hk X i D x) (A^(4*D+15)*H+2*Real.exp (-(16:ℝ)*A)) := by
  let b := d.hit_list hk X (le_refl i) D x
  obtain ⟨ρ,hρ⟩ := upper_cell b.S (fun e => (d.pairs hk).radius e.1)
  have he := d.offset_bill hk X b.S b.hs b.L b.measured b.x D 16 hA hw hn
    (fun l _ hl => hcal _ hl) hh (le_refl (Real.exp (10*A)))
    (add_nonneg (le_refl (0:ℝ)) (le_refl (0:ℝ))) b.size b.near
    (ρ:=ρ) (fun t p hp _ _ => hr _ (b.after _ hp) p.1.1.1.isLt (place p.1 t))
    (fun _ p hp _ h => False.elim (not_lt.mpr (hρ p hp) h))
  have hv := b.value
  dsimp only at hv he
  rw [←hv] at he
  have hg := he.bound (by decide) (d.hits_measured hk X i D x)
  exact hg.mono (by simp only [add_zero,mul_zero,zero_add,two_mul,add_assoc,le_refl])

end Board
end Gauge
end Critical.Shield.Method.Vary
