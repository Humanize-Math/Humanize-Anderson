import Critical.AnnulusFreeJumpPrice
import Critical.AnnulusFrozenPatch
import Critical.AnnulusEvenPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def frozenLocalCost (hj : j < endIndex) (X : TangentV) (a : (ℕ → Ω) → ℕ → ℝ)
    (z : ℕ → Ω) :=
  (d.frozenSite (j:=j+1) hj).S * (scaling w A (r₀) X *
    Room.payment s (level s N θ j) (level s N θ (j+1)) (a z))

def FrozenPaid (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ (hj : j < endIndex) (x : UnitTorus),
    ∃ a : (ℕ → Ω) → ℕ → ℝ, (∀ᵐ z ∂d.frozenPointLaw (j+1), d.frozenActive hj X z x (a z)) ∧
      Even.Capped (d.frozenPointLaw (j+1)) 128 (d.frozenLocalCost hj X a)
        (jumpLimit N H/2 / coefficient β)

theorem frozen_mask_price (hk : k ≤ endIndex) (hl : l < level s N θ k)
    (hh : d.FrozenHigh X 256 H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hr : d.FrozenPrice hk X l H c) (x : UnitTorus) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Even.Bound (d.frozenPointLaw k) 128 Y (fluctuation m A*((σ₀)⁻¹*(2*((A^32)⁻¹*H)))) ∧
      ∀ᵐ z ∂d.frozenPointLaw k, ∀ a, dist a x ≤ A^4 * Real.sqrt (s.grid.t (l+1)) →
        |(h₀).frozenRate l z (v₀) (d.frozenState hk X z l) a| ≤ Y z := by
  let V (z) := d.frozenState hk X z l
  let c₀ := (σ₀)
  have hc : 0 < c₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht := hl.trans_le (s.scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,hmom,hy⟩ := (h₀).frozen_mask_envelope ht (v₀) V
    (E:=(h₀).frozenSafe (level s N θ k)) (S₀:=∅) (L:=2*((A^32)⁻¹*H))
    hc (by positivity : 0 ≤ A^4) (by
      simp only [Set.diff_empty]
      exact d.frozen_fill hk hl hh hp hm ha hb hr) x
  refine ⟨c₀⁻¹ • Y,fun z => mul_nonneg (inv_nonneg.mpr hc.le) (hY z),?_,?_⟩
  · have hy' := hmom.scale c₀⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hy'
    refine hy'.mono (le_of_eq ?_)
    unfold fluctuation c₀
    ring
  · filter_upwards [hy] with z hz
    exact fun a h₁ => (le_inv_mul_iff₀ hc).mpr (hz (by simp) a h₁)

end Board
end Gauge
end Critical.Shield.Method.Vary
