import Critical.AnnulusFrozenExtend
import Critical.AnnulusFrozenIntegrable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSubtractFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenSubtractSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenSubtractBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)

theorem term_moment (hk : k ≤ endIndex) (X : TangentV) {p : Links N A θ k}
    (hp : p ∈ (d.pairs hk).active) (n : ℕ) :
    MemLp (fun q : (ℕ → Ω) × UnitTorus => (d.motion hk X).perturb.term q.2 p q.1)
      n ((ν₀).prod volume) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  exact term_lp W (d.motion hk X).measures ((d.pairs hk).stencil (endLevel)) p hp n

theorem term_integrable (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ (d.pairs hk).active,
      Integrable (fun t => (d.motion hk X).perturb.term t p z) volume := by
  refine (ae_ball_iff (d.pairs hk).active.countable_toSet).mpr (fun p hp => ?_)
  have hu := d.term_moment hk X hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

theorem prefix_average (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, (d.motion hk X).perturb.average volume z -
      (d.motion (hi.trans hk) X).perturb.average volume z =
      ∫ t, ∑ p ∈ d.batch hk i, (d.motion hk X).perturb.term t p z := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let F := (d.motion hk X).perturb
  let G := (d.motion (hi.trans hk) X).perturb
  let V (p) (q : (ℕ → Ω) × UnitTorus) := F.term q.2 p q.1
  have hm (p) : StronglyMeasurable (V p) :=
    measured_term W (d.motion hk X).measures ((d.pairs hk).stencil (endLevel)) p
  have hh : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      F.raw t z - G.raw t z = ∑ p ∈ d.batch hk i, V p (z,t) := by
    have hu := (d.motion hk X).measures.measured_raw W ((d.pairs hk).stencil (endLevel))
    have hv := (d.motion (hi.trans hk) X).measures.measured_raw W
      ((d.pairs (hi.trans hk)).stencil (endLevel))
    have hs := Finset.stronglyMeasurable_sum (d.batch hk i) (fun p _ => hm p)
    exact (Measure.ae_ae_comm (p:=fun z t =>
      F.raw t z - G.raw t z = ∑ p ∈ d.batch hk i, V p (z,t)) (measurableSet_eq_fun
        (hu.sub hv).measurable hs.measurable)).mpr (.of_forall (d.prefix_raw hi hk X))
  filter_upwards [hh,d.term_integrable hk X,d.term_integrable (hi.trans hk) X] with z hz hF hG
  have hi₀ : Integrable (fun t => F.raw t z) volume :=
    integrable_finset_sum (d.pairs hk).active hF
  have hj₀ : Integrable (fun t => G.raw t z) volume :=
    integrable_finset_sum (d.pairs (hi.trans hk)).active hG
  exact (integral_sub hi₀ hj₀).symm.trans (integral_congr_ae hz)

end Board
end Gauge
end Critical.Shield.Method.Vary
