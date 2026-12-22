import Critical.AnnulusFrozenHit
import Critical.AnnulusFrozenRelayBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenItemFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even.Pieces
variable {lo D : ℕ} {a₁ a₂ : ℝ}

theorem hit_price (hk : k ≤ endIndex) (X : TangentV) (hi : lo ≤ i)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (H : ℝ) (x : UnitTorus) :
    d.NextCost hk X l lo D a₁ a₂ H
      (fun z => A^D * d.hitSum hk X i D x z) := by
  refine ⟨fun _ => 0,d.hitSum hk X i D x,?_,⟨d.hit_list hk X hi D x⟩,?_⟩
  · have hz := RawMajor.zero W (sensorRadius s l) 128
    have hu : Allowance W (sensorRadius s l) 128 (fun _ => 0) 0 0 0 0 :=
      Allowance.of_raw hz (.of_forall fun _ => le_rfl)
    exact hu.mono (by simpa) (by simpa) (by positivity) (by positivity)
  have hA : 0 ≤ A := by linarith only [s.large]
  exact .of_forall fun z => by simp [norm_mul,Real.norm_of_nonneg (pow_nonneg hA D)]

local notation "stop" => pause s N θ k i

/-- Operator norm and support estimates need only be proved on the
individual fresh directions, before averaging over the translated grids. -/
def EachRate (hk : k ≤ endIndex) (X : TangentV) (hl : l < s.grid.k)
    (hp : RateProbes s K) (i D : ℕ) (E : Set (ℕ → Ω)) :=
  ∀ x, ∀ᵐ z ∂μ₀, z ∉ E → ∀ᵐ t ∂(volume : Measure UnitTorus),
    ∀ p ∈ d.batch hk (pause s N θ k i),
    let U := (d.motion hk X).perturb.term t p z
    ‖d.sensorLine hl hp z x U‖ ≤ A^D * (hits D x t p * ‖U‖)

theorem each_rate (hk : k ≤ endIndex) (hl : l < s.grid.k) (hp : RateProbes s K)
    (hr : d.EachRate hk X hl hp i D E) (x : UnitTorus) (hσ : 0 ≤ σ₀) :
    ∀ᵐ z ∂μ₀, z ∉ E → ‖d.frozenRecent hk X i l z x‖ ≤
      σ₀ * ‖A^D * d.hitSum hk X (stop) D x z‖ := by
  filter_upwards [hr x,ae_restrict_of_ae (d.recent_exact hk X i hl hp),
    ae_restrict_of_ae (d.hits_integrable hk X D x)] with z hz ht hu
  intro he
  rw [ht x,norm_mul,Real.norm_of_nonneg hσ,norm_norm]
  refine mul_le_mul_of_nonneg_left (?_ : _ ≤ ‖A^D * d.hitSum hk X (stop) D x z‖) hσ
  refine le_trans ?_ (Real.le_norm_self _)
  rw [hitSum,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hu (stop)).const_mul _) ?_
  filter_upwards [hz he] with t hp'
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => hp' p hp)

theorem hit_ticket (hk : k ≤ endIndex) (hl : l < s.grid.k) (hp : RateProbes s K)
    (hr : d.EachRate hk X hl hp i D E) (hσ : 0 ≤ σ₀) (hi : lo ≤ stop)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (H : ℝ) (x : UnitTorus) :
    ∃ Z, d.NextCost hk X l lo D a₁ a₂ H Z ∧
      ∀ᵐ z ∂μ₀, z ∉ E → ‖d.frozenRecent hk X i l z x‖ ≤ σ₀ * ‖Z z‖ :=
  ⟨_,d.hit_price hk X hi ha hb H x,d.each_rate hk hl hp hr x hσ⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
