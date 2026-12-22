import PaperAlignment.ShapeJumpStopped
import PaperAlignment.ShapeJumpCollect
import PaperAlignment.ShapeJumpShared
import Critical.TangentSlotPulseMeasures

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpMeasuredSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpMeasuredBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
theorem shapeMeasuredStopped (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hprof : m.Profiles) (M c θ : ℝ) {χ : ℝ} (hχ : 0 < χ)
    {r f n b : ℕ} (hfar : 5 ≤ f) (hb : 2 ≤ θ*b) (hf : pdepth θ (f+2+2*(4*n)) ≤ r)
    (ht : historyWidth (2*n*b) ≤ f+2+2*(4*n)) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} (d : Board (F₀.pinned rₛ) w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → d.SafeCost → d.Certified → ∀ (h : Regime C N θ)
      (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {u c' : ℝ} {E : Set (ℕ → Ω)},
      d.FrozenSurvey (j+1) f n u χ c' E →
      ∀ {a b' : ℝ} {Y : MatrixData}, |a| ≤ A → |b'| ≤ A → ‖Y‖ ≤ A → ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.ShapeSolve.test d₀ a b' Y x
      let H := d.shapeRequest d₀ e.size x X j
      0 ≤ H → Move.Full d X 128 H c → d.shapeEarlierGuards d₀ e.size x X j (r+2*n*b+2) χ →
      ∀ l ∈ between (F₀.pinned rₛ) N θ j, d.shapePulseShifts hj X l f n (r+2*n*b+2) H χ E →
      d.shapeStoppedMoment hj X l f n (strip χ A*(A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X)) E := by
  obtain ⟨e₀,hp₀⟩ := shapeShortPrefixPrice W φ ψ m hB hprof (r+2*n*b+2) θ M hχ
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (pulse_exponent (r+2*n*b+2+e₀) hχ)
  filter_upwards [hp₀,shapeSharedPulse W φ ψ m B c hχ (r+2*n*b+2),shapeStopping W φ ψ m B c,count_length θ,
      eventually_ge_atTop A₀,eventually_ge_atTop (4:ℝ),
      eventually_ge_atTop (seedPulseFactor q B)]
    with N hprefix hshared hc hn h₁ h₂ h₃ A C J w F₀ rₛ d hs hw hsafe hcert h hg hq j hj u c' E hy a b' Y ha hb' hY x e d₀ X H hH hm hguards l hl hp i hi hi' hmin hmax p
  let S := d.shapeSlotSafe (j+1) E
  have he := hi.trans (Finset.mem_Ico.mp hl).2
  have hS : MeasurableSet S :=
    (d.room.self_of_nhds.safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small hj).bound).diff hy.measurable
  have hSi : S ⊆ d.room.self_of_nhds.safe i := by
    exact fun _ hz => Shot.later_safe d.room.self_of_nhds he.le hz.1
  have hu := d.shapeCollectPrice (χ:=χ) h hg hq x X hj (e₀:=e₀) (h₃.trans d.fit.low)
    he hi' S hS hSi (hc d (r+2*n*b+2)) p
    (fun ho z hz => d.band_choice h hj h₂ hb hf ht hl hi hmax ho p
      (d.stopped_compact hs hy hz.2)) hH hm
    (fun hjo => hprefix d hw hj hsafe (fun i _ hi => hcert i hi) h hg hq ha hb' hY x hi' he hjo p E)
    (by
      intro ho k hk hr hκ
      have ht' := d.before_pulse h hj hl hi hfar hmin
      have hw₁ := hshared d h hg hq hj x X hm hguards hi' ht' hk hr p E
      have hw₂ := hp ho i hi hi' hmin hmax k hk hr p
      have hsum := hw₁.sub hw₂ (by decide)
      rw [←add_div,add_halves] at hsum
      rw [d.shapePulseShift hκ _ X i _ p]
      exact hsum.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  have hσ : 0 < scaling w A (Tangent.Radii.radius N A θ 0) X := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcount : (j:ℝ)+1 ≤ A := by
    rw [←Nat.cast_succ]
    exact (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans (hn d.fit)
  refine Capped.mono (hu.weighted (inv_nonneg.mpr hσ.le) ?_)
    (shapePulseEnvelope (by linarith only [h₂.trans d.fit.low]) hcount hH
      (hA A (h₁.trans d.fit.low)) r hσ)
  filter_upwards [ae_mono (Measure.restrict_mono hSi le_rfl)
    (d.shapePulsePrice (X:=X) (sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B) hj hi' p)] with z hz
  have hp := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz.ge) hσ
  rw [← hz,inv_mul_cancel_left₀ hσ.ne',Real.norm_of_nonneg hp]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
