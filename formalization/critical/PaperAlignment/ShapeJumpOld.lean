import PaperAlignment.ShapeJumpPrecision
import PaperAlignment.ShapeJumpSelect
import PaperAlignment.ShapeJumpTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpOldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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

local instance shapeJumpOldSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpOldBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal
local notation "ind" => level (F₀.pinned rₛ) N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

theorem shapePulseOld (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ K : ℝ)
    (n r : ℕ) (hr : 2 ≤ θ*r) (f : ℕ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned rₛ) w A θ M) {C ε D κ C₀ : ℝ} {o j l a : ℕ}
      {u c χ H : ℝ} {E : Set (ℕ → Ω)} {X : TangentV},
      j < Tangent.Radii.count A A θ → d.DecisionSignals → d.SensorLine →
      Regime C A θ → d.driftSlotReady X → 0 ≤ H →
      (∀ i, j-(slotLag θ n r+depth θ) ≤ i → i ≤ j →
        (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(slotLag θ n r+depth θ)*H) →
      let width := f+2+2*(4*n)
      l ∈ between (F.pinned rₛ) A θ j →
      A^width * F.grid.t 0 < F.grid.t (l+1) →
      slotOfferWidth θ n r ≤ width → slotDepth θ n r ≤ width →
      restartPower θ n r width + 1 ≤ a → historyExponent m + 61 ≤ u →
      historyExponent m + 60 ≤ c → d.FrozenSurvey (j+1) f n u χ c E →
      0 ≤ ε → FrozenWindow (F.pinned rₛ) width n 1 K (historyExponent m+112) C₀ ε D κ o →
      d.shapeOldWindows j l (j-a) u
        (A^(a+13)*H/scaling w A (Tangent.Radii.radius A A θ 0) X) X := by
  filter_upwards [shapeWindowSelect W φ ψ m B M θ n r hr,
    eventually_ge_atTop (Room.startFactor B), cube_price M,
    Reset.eventually_poly (show (0:ℝ)<1 by norm_num) 12 1,
    Clearing.shapePrecise (K:=K) W φ ψ m B M θ (f+2+2*(4*n)) n r
      (show historyExponent m+87 ≤ historyExponent m+112 by linarith)]
    with A hsel hm hC hA hpay F rₛ w d C ε D κ C₀ o j l a' u c χ H E X hj hdec hline g hr' hH
      hnear width hl ht hw hf ha' hu hc' hsur hε hp'
  have hex : A^12 ≤ Real.exp A := by simpa only [mul_one,one_mul] using hA
  have ho : slotOfferPower θ n r ≤ restartPower θ n r width := by
    unfold slotOfferPower restartPower
    omega
  have hne : depth θ ≤ slotOfferPower θ n r := by unfold slotOfferPower; omega
  have hlate : slotLag θ n r + depth θ ≤ j := d.slot_late g hj hl hm ht hw
  have hwidth : 4*slotLag θ n r ≤ width := by unfold slotOfferWidth at hw; omega
  refine d.shapeSpreadRecover hr'.1 (hC d.fit).2.1 hex (by omega : depth θ ≤ a') hH ?_
  refine hsel d hj hl g ht hw hf ho ha' hu hH hr' ?_ ?_
  · exact hnear
  intro k hk hkj hke y
  obtain ⟨Z,hF,hfee,hz,hcloud,hw'⟩ := Clearing.shapeCover hj hkj g hdec hr' hc' hsur
  refine ⟨Z,hF,hfee,hz,hcloud,?_⟩
  have h₁ (i : ℕ) (hi : i ∈ backWindows θ n r k) :
      (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(slotLag θ n r+depth θ)*H := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
    exact hnear _ (by omega) (by omega)
  exact Clearing.shapeDifferenceMono
    (hpay d hj hl hkj g (by omega) hwidth hline hdec hε hp' hw' hH hr' h₁ y)
    le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show historyExponent m+43 ≤ u-18 by linarith only [hu]) F.pos.le)) le_rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
end
