import Critical.AnnulusFrozenJetCap
import Critical.AnnulusFrozenCubeRow
import Critical.AnnulusEvenStandard
import Critical.AnnulusEvenHigh
import Critical.AnnulusEvenSum
import Critical.AnnulusFrozenBook

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRetentionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




/-- Three deterministic costs needed to discard the unsafe set, all
independent of the partition parameters and the trial direction. -/
structure Retention (d : Board s w N θ M) : Prop where
  jet : ∀ X, d.JetCap X (Real.exp ((historyExponent m+10)*A))
  first : kineticCost s + Real.exp ((historyExponent m+10)*A) ≤ Real.exp ((historyExponent m+11)*A)
  motion : ∀ (X : TangentV) {k : ℕ} (hk : k ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Capped ν₀ 128 (d.U hk X l) (Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X)
  report : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A

theorem retention (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → d.Retention := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| (jet_capped W φ m B hM).and
    ((Gauge.account W φ m B).and ((annularGain_large 64).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and
        (Real.tendsto_exp_atTop.eventually
          (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw
  obtain ⟨hj,ha,hg,hc,hr⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  refine ⟨hj d hl hw,?_,?_,hr⟩
  · have hb := bill_price (s:=s) (ha _)
      (by linarith only [historyExponent_nonneg m] : 10 ≤ historyExponent m + 10)
    rwa [show historyExponent m+10+1=historyExponent m+11 by ring] at hb
  intro X k hk l hℓ
  exact d.response_ceiling (by decide : (64:ℕ) ≠ 0) hk X (hc _ heps _) hg l hℓ

end Board
end Gauge
end Critical.Shield.Method.Vary
