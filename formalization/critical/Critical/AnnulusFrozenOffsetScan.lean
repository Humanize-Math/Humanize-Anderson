import Critical.AnnulusFrozenGateSum
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenOffsetScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenOffsetScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenOffsetScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


theorem offset_scan (hk : k ≤ endIndex) (X : TangentV)
    (S : Finset (Marker N A θ k × Marker N A θ k)) (hs : S ⊆ (d.pairs hk).active)
    (L : UnitTorus → Marker N A θ k × Marker N A θ k → ℝ)
    (hL : ∀ i, Measurable (fun t => L t i))
    {δ : ℝ} (hK : 2 ≤ K) (he : 0 < ε) (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (hr : 0 ≤ r₁+δ)
    (hc : ∀ t, totalWeight (d.pairs hk) S (L t) ≤ c)
    (hv : ∀ t, ∀ i ∈ S, L t i ≠ 0 →
      Allowance W ρ 128 (fun z => d.reading (i.1.1.1.isLt.trans_le hk) X (place i.1 t) z /
          Shot.factor A (r₀) w.2.1.2.1 X) a₁ a₂ r₁ δ) :
    let b := d.motion hk X
    Allowance W ρ 128 (fun z => ∫ t, ∑ i ∈ S, L t i * ‖b.perturb.term t i z‖
      ∂(b.offset : Measure UnitTorus)) (c*pairFee K a₁) (c*pairFee K a₂)
        (c*pairLoss A K (r₁+δ)) ε := by
  intro b
  let G := scan (d.walk X k) N θ k
  refine gated_average ((h₀).channels (endLevel)) G (d.pairs hk) S hs L hL
    (b.offset : Measure UnitTorus) hK he ha hb hr hc ?_
  intro t i hi h'
  refine (hv t i hi h').major ?_
  have hq : G.G i.1 t =ᵐ[ν₀] d.sampleRow hk X i.1 t :=
    (d.row_formula hk X i.1.1.1.isLt).mono fun _ hz => hz (place i.1 t)
  filter_upwards [hq] with z hz
  rw [hz,sampleRow]
  by_cases hg : z ∈ d.good
  · rw [indicator_of_mem hg,Real.norm_eq_abs, Real.norm_eq_abs]
    exact Shot.trim_self _ _
  rw [indicator_of_not_mem hg,norm_zero]
  exact norm_nonneg _

end Board
end Gauge
end Critical.Shield.Method.Vary
