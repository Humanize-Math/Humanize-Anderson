import Critical.TransitArcGreenStore
import Critical.TransitTrialRestarts
import PaperAlignment.PowerLensImmediateWindows

/-! The restart collection at any single block. Neither the observation norm
    nor any of the earlier norms have to be monotone. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateRestartsarcGreenStoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

local instance ulImmediateRestartsarcGreenStoreSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulImmediateRestartsarcGreenStoreBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ} {r : ℕ} {χ : ℝ}

variable {e : ℕ}


open Alarm.OffBall

set_option Elab.async false
theorem SensorSetup.moving_windows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ →
    ∃ r o : ℕ, recentDepth θ ≤ r ∧ ∀ᶠ N in atTop,
    ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → ‖w.2.1.2.1‖ ≤ 1 →
      Regime C N θ → d.SafeCost → ∀ {X : TangentV} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ∀ {j l e D : ℕ}, j < Tangent.Radii.count N A θ → l ∈ between s N θ j →
      (∀ i ≤ j, d.physicalReadings.D i X ≤ A^(j-i)*H) →
      A^o * s.grid.t 0 < s.grid.t (l+1) →
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      d.SourceRows j e → r+4 ≤ D → 12+e ≤ D →
      let a₁ := A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X
      d.Restarts j l (j-r) D 15 a₁ (Real.exp ((frozenExponent q m.H K+100)*A)) X := by
  have hu : 0 ≤ u := by linarith only [h.large,historyExponent_nonneg m]
  have hs := stopped_survey W φ m hB family hu hcover h.spatial h.restart hT hh hδ hβ hg
  let η := max 0 (frozenExponent q m.H K) + 26
  have hη₀ : 0 ≤ η := add_nonneg (le_max_left _ _) (by norm_num)
  have he₀ : historyExponent m+87 ≤ η := by
    unfold η
    linarith only [frozenExponent_history m K,le_max_right 0 (frozenExponent q m.H K)]
  obtain ⟨C₀,_,hwindow₀⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K hη₀).choose_spec
    (q:=q) rfl (m:=m) ((le_max_left _ _).trans h.width) h.localized family
  have hwin := moving_old_windows W φ m hB K h.localized family hT hh hδ hβ hg hd
    hcover he₀ ⟨C₀,hwindow₀⟩
  filter_upwards [hs,hwin] with R hs hwin
  filter_upwards [hs,hwin] with J hs hwin
  obtain ⟨n,_,χ,_,hv⟩ := hs
  intro θ M hθ
  let b := ⌈2/θ⌉₊
  let f := slotOfferWidth θ n b + slotDepth θ n b
  let width := f+2+2*(4*n)
  let r := max (restartPower θ n b width + 1) (recentDepth θ)
  have ht : 2 ≤ θ*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  refine ⟨r,width,le_max_right _ _,?_⟩
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hv f)
  filter_upwards [hwin M θ n b ht f, trial_restarts W φ m B M θ hh, eventually_ge_atTop A₀]
    with N hw₀ hres hn
  intro A C w s d hsig hline hw ht' hg' hr hsc X H hH hvel j l e D hj hl hX hy hx hrow hD he a₁
  have hrep := (h₀' A (hn.trans d.fit.low) d hsig hw ht' (k:=j+1) hj).1
  let u' := frozenExponent q m.H K+115
  have h₁ : historyExponent m+61 ≤ u' := by
    unfold u'
    linarith only [frozenExponent_history m K]
  have h₂ : u' ≤ u := by unfold u';linarith only [h.large']
  have hold := hw₀ d hsig hline hw ht' hr hg' hH hj hX hl hy
    (by unfold f; omega) (by unfold f; omega) (le_max_left _ (recentDepth θ)) h₁
    (by linarith only [frozenExponent_history m K]) (d.frozen_smaller hrep h₂)
  have hnear (i : ℕ) (hi : j-r ≤ i) (hi' : i ≤ j) :
      d.physicalReadings.D i X ≤ A^r * H :=
    (hX i hi').trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low) (by omega)) hH)
  have he' := hres d hj hw hg' hr hsc hH hvel hnear hx hrow hD he h₁ hold
  rw [show u'-15 = frozenExponent q m.H K+100 by unfold u';ring] at he'
  exact he'

end Board
end Gauge
end Critical.Shield.Method.Vary
end

