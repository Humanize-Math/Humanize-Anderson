import PaperAlignment.ShapeJumpFork
import Critical.AnnulusFrozenHit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTermsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpTermsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTermsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

theorem shapeProlongRate (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) (t : UnitTorus)
    (p : Links N A θ i) :
    (shapeMotion d (hi.trans hk) X).perturb.term t p =ᵐ[ν₀]
      (shapeMotion d hk X).perturb.term t (extendLink hi p) := by
  let L := (h₀).channels ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))
  let Y := scan (motionRows d X i) N θ i
  let Y' := scan (motionRows d X k) N θ k
  let q := extendLink hi p
  have he : Y.G p.1 t = Y'.G q.1 t := by
    change (motionRows d X i p.1.1.1).read (place p.1 t) =
      (motionRows d X k p.1.1.1).read (place p.1 t)
    rw [scan_kept d X p.1.1.1.isLt,scan_kept d X (p.1.1.1.isLt.trans_le hi)]
  exact Raw.Readings.equal_term W (Y.readings W L) ((d.pairs (hi.trans hk)).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)))
    (Y'.readings W L) ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))) t p q rfl rfl rfl rfl
    (congrArg (Raw.Scan.rebuild W L).average he)

theorem shapePrefixRaw (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) (t : UnitTorus) :
    ∀ᵐ z ∂ν₀, (shapeMotion d hk X).perturb.raw t z -
      (shapeMotion d (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ d.batch hk i, (shapeMotion d hk X).perturb.term t p z := by
  let F := (shapeMotion d hk X).perturb
  let S := (d.pairs hk).active
  have he : (d.pairs (hi.trans hk)).active.image (extendLink hi) =
      S.filter (fun p => (p.1.1.1:ℕ) < i) := prefix_links hi
  filter_upwards [ae_all_iff.mpr (d.shapeProlongRate hi hk X t)] with z hz
  have hu : (shapeMotion d (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ S.filter (fun p => (p.1.1.1:ℕ) < i), F.term t p z := by
    rw [← he,Finset.sum_image (extendLink_injective (N:=N) (A:=A) (θ:=θ) hi).injOn]
    exact Finset.sum_congr rfl fun p _ => hz p
  rw [hu,sub_eq_iff_eq_add']
  have hb := Finset.sum_filter_add_sum_filter_not S (fun p => (p.1.1.1:ℕ) < i)
    (fun p => F.term t p z)
  simp only [not_lt] at hb
  exact hb.symm

theorem shapeTermMoment (hk : k ≤ endIndex) (X : TangentV) {p : Links N A θ k}
    (hp : p ∈ (d.pairs hk).active) (n : ℕ) :
    MemLp (fun q : (ℕ → Ω) × UnitTorus => (shapeMotion d hk X).perturb.term q.2 p q.1)
      n ((ν₀).prod volume) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  exact term_lp W (shapeMotion d hk X).measures ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))) p hp n

theorem shapeTermIntegrable (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ (d.pairs hk).active,
      Integrable (fun t => (shapeMotion d hk X).perturb.term t p z) volume := by
  refine (ae_ball_iff (d.pairs hk).active.countable_toSet).mpr (fun p hp => ?_)
  have hu := d.shapeTermMoment hk X hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

theorem shapePrefixAverage (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, (shapeMotion d hk X).perturb.average volume z -
      (shapeMotion d (hi.trans hk) X).perturb.average volume z =
      ∫ t, ∑ p ∈ d.batch hk i, (shapeMotion d hk X).perturb.term t p z := by
  letI : MeasurableSpace (Directions ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) := borel _
  letI : BorelSpace (Directions ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) := ⟨rfl⟩
  let F := (shapeMotion d hk X).perturb
  let G := (shapeMotion d (hi.trans hk) X).perturb
  let V (p) (q : (ℕ → Ω) × UnitTorus) := F.term q.2 p q.1
  have hm (p) : StronglyMeasurable (V p) :=
    measured_term W (shapeMotion d hk X).measures ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))) p
  have hh : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      F.raw t z - G.raw t z = ∑ p ∈ d.batch hk i, V p (z,t) := by
    have hu := (shapeMotion d hk X).measures.measured_raw W ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)))
    have hv := (shapeMotion d (hi.trans hk) X).measures.measured_raw W
      ((d.pairs (hi.trans hk)).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)))
    have hs := Finset.stronglyMeasurable_sum (d.batch hk i) (fun p _ => hm p)
    exact (Measure.ae_ae_comm (p:=fun z t =>
      F.raw t z - G.raw t z = ∑ p ∈ d.batch hk i, V p (z,t)) (measurableSet_eq_fun
        (hu.sub hv).measurable hs.measurable)).mpr (.of_forall (d.shapePrefixRaw hi hk X))
  filter_upwards [hh,d.shapeTermIntegrable hk X,d.shapeTermIntegrable (hi.trans hk) X] with z hz hF hG
  have hi₀ : Integrable (fun t => F.raw t z) volume :=
    integrable_finset_sum (d.pairs hk).active hF
  have hj₀ : Integrable (fun t => G.raw t z) volume :=
    integrable_finset_sum (d.pairs (hi.trans hk)).active hG
  exact (integral_sub hi₀ hj₀).symm.trans (integral_congr_ae hz)

def shapeHitSum (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) :=
  ∫ t, ∑ p ∈ d.batch hk i, hits D x t p * ‖(shapeMotion d hk X).perturb.term t p z‖

def shapeHitList (hk : k ≤ endIndex) (X : TangentV)
    (hi : lo ≤ i) (D : ℕ) (x : UnitTorus) :
    d.shapeWindowList hk X lo D (d.shapeHitSum hk X i D x) where
  S := d.batch hk i
  hs := Finset.filter_subset _ _
  after _ hp := hi.trans (Finset.mem_filter.mp hp).2
  L := hits D x
  measured := hits_meas D x
  size t p _ := hits_size D x t p
  x := x
  near t p _ h := by
    unfold hits at h
    exact of_not_not fun hb => h (if_neg hb)
  value := rfl

theorem shapeHitsIntegrable (hk : k ≤ endIndex) (X : TangentV) (D : ℕ) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ i, Integrable (fun t => ∑ p ∈ d.batch hk i,
      hits D x t p * ‖(shapeMotion d hk X).perturb.term t p z‖) volume := by
  filter_upwards [d.shapeTermIntegrable hk X] with z hz
  intro i
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  exact hu.norm.bdd_mul (hits_meas D x p).aestronglyMeasurable
    ⟨1,fun t => hits_size D x t p⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
