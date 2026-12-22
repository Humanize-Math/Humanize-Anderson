import Critical.AnnulusFrozenControl
import Critical.AnnulusFrozenSurvey
import Critical.AnnulusFrozenRelay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def frozenShieldPrice (q : Plan β) (h K u : ℝ) :=
  max (256*(frozenExponent q h K+11)+10) (256*((u+1)+2))

def frozenException (k f n : ℕ) :=
  (h₀).frozenCloud (level s N θ k) n (f+2+2*(4*n))

theorem frozen_ledger (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ {R J u χ : ℝ}, 0 < R → 0 < J → 0 ≤ u → 0 < χ →
    LockedControl W φ m B (2*J) (2*(2*R)) χ (frozenShieldPrice q h K u) →
    ∃ n : ℕ, 0 < n ∧ ∀ a f : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      Through (s.lockedRolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C r b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |r| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial r b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        d.FrozenStages hj X a f n u H (d.frozenException (j+1) f n) →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨L,hL⟩ := frozen_stage_wide W φ q hB h hb K
  refine ⟨L,?_⟩
  intro m hm hw hloc hfam hβ hg R J u χ hR hJ hu hχ hctrl
  have hc : 0 ≤ frozenExponent q h K := by
    rw [←hm,frozenExponent_eq]
    have h₁ := allGain_nn m K
    have h₂ := q.setup.loss.pos
    have h₃ := historyExponent_nonneg m
    positivity
  obtain ⟨n,hn,hs⟩ := hctrl.native hχ hfam.profiles hB
    (by positivity : 0 ≤ 256*(frozenExponent q h K+11)) (le_max_left _ _)
    (by positivity : 0 ≤ 256*((u+1)+2)) (le_max_right _ _)
  obtain ⟨n',hn',hs'⟩ := frozen_survey hJ hR hu hc hχ hn hβ hg hs
  refine ⟨n',hn',?_⟩
  intro a f hf
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hs' f)
  filter_upwards [hL hm hw hloc hfam hχ a f n' hf,eventually_ge_atTop T]
    with N he hN A θ M s w d hp hz C r b g hg hq hr hb z p x X j hj H hst
  exact he d hp g hg hq hr hb x hj (ht A (hN.trans d.fit.low) d hp hz hj) hst

end Board
end Gauge
end Critical.Shield.Method.Vary
