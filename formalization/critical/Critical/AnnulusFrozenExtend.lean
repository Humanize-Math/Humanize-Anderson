import Critical.AnnulusFrozenEmbed
import Critical.AnnulusFrozenEquiv

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenExtendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance annulusFrozenExtendSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenExtendBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

theorem prolong_rate (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) (t : UnitTorus)
    (p : Links N A θ i) :
    (d.motion (hi.trans hk) X).perturb.term t p =ᵐ[ν₀]
      (d.motion hk X).perturb.term t (extendLink hi p) := by
  let L := (h₀).channels (endLevel)
  let Y := scan (d.walk X i) N θ i
  let Y' := scan (d.walk X k) N θ k
  let q := extendLink hi p
  have he : Y.G p.1 t = Y'.G q.1 t := by
    change (d.walk X i p.1.1.1).read (place p.1 t) =
      (d.walk X k p.1.1.1).read (place p.1 t)
    rw [d.kept X p.1.1.1.isLt,d.kept X (p.1.1.1.isLt.trans_le hi)]
  exact Raw.Readings.equal_term W (Y.readings W L) ((d.pairs (hi.trans hk)).stencil (endLevel))
    (Y'.readings W L) ((d.pairs hk).stencil (endLevel)) t p q rfl rfl rfl rfl
    (congrArg (Raw.Scan.rebuild W L).average he)

def batch (hk : k ≤ endIndex) (i : ℕ) := (d.pairs hk).active.filter (fun p => i ≤ (p.1.1.1:ℕ))

theorem prefix_raw (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) (t : UnitTorus) :
    ∀ᵐ z ∂ν₀, (d.motion hk X).perturb.raw t z -
      (d.motion (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ d.batch hk i, (d.motion hk X).perturb.term t p z := by
  let F := (d.motion hk X).perturb
  let S := (d.pairs hk).active
  have he : (d.pairs (hi.trans hk)).active.image (extendLink hi) =
      S.filter (fun p => (p.1.1.1:ℕ) < i) := prefix_links hi
  filter_upwards [ae_all_iff.mpr (d.prolong_rate hi hk X t)] with z hz
  have hu : (d.motion (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ S.filter (fun p => (p.1.1.1:ℕ) < i), F.term t p z := by
    rw [← he,Finset.sum_image (extendLink_injective (N:=N) (A:=A) (θ:=θ) hi).injOn]
    exact Finset.sum_congr rfl fun p _ => hz p
  rw [hu,sub_eq_iff_eq_add']
  have hb := Finset.sum_filter_add_sum_filter_not S (fun p => (p.1.1.1:ℕ) < i)
    (fun p => F.term t p z)
  simp only [not_lt] at hb
  exact hb.symm

end Board
end Gauge
end Critical.Shield.Method.Vary
