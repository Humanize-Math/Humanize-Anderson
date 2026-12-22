import Critical.TangentSlotCollectPrice
import Critical.TangentSlotEnvelope
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records d.room.self_of_nhds (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotMeasuredSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotMeasuredBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



theorem measured_stopped (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c θ : ℝ)
    (hd : DecisionJets W φ m B) {χ : ℝ} (hχ : 0 < χ)
    {r f n b : ℕ} (hb : 2 ≤ θ*b) (hf : pdepth θ (f+2+2*(4*n)) ≤ r)
    (ht : historyWidth (2*n*b) ≤ f+2+2*(4*n)) :
    ∀ᶠ N in atTop, ∀ {A M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → ∀ (h : Regime C N θ)
      (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {u c' : ℝ} {E : Set (ℕ → Ω)},
      d.FrozenSurvey (j+1) f n u χ c' E →
      ∀ (x X : TangentV), X.2.2.2 = x.2.2.2 →
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.request d₀ e.size x X j
      d.Scalable X H c → d.MeasuredSlices hj X r f n b u H χ E →
      d.StoppedSlices hj X r f n u H χ E := by
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (pulse_exponent (r+2*n*b+2) hχ)
  filter_upwards [stop_charges W φ m B c,count_length θ,
      eventually_ge_atTop A₀,eventually_ge_atTop (4:ℝ),
      eventually_ge_atTop (seedPulseFactor q B)]
    with N hc hn h₁ h₂ h₃ A M C w s d hs h hg hq j hj u c' E hy x X hv e d₀ H hm hx
      hne l hl hgap
  obtain ⟨hold,hp⟩ := hx hne l hl hgap
  refine ⟨hold,?_⟩
  intro i hi hi' hmin hmax p
  let S := d.slotSafe (j+1) E
  have he := hi.trans (Finset.mem_Ico.mp hl).2
  have hS : MeasurableSet S :=
    (d.room.self_of_nhds.frozenSafe_meas (s.scheduled d.fit d.small hj).bound).diff hy.measurable
  have hSi : S ⊆ d.room.self_of_nhds.safe i := by
    rw [← hs.safe hi'.le]
    exact fun _ hz => d.room.self_of_nhds.frozen_later he.le hz.1
  have hh := hp i hi hi' hmin hmax p
  have hH : 0 ≤ H := by
    refine d.request_pos d₀ ?_ x X hj.le
    have hh := zero_lt_one.trans_le h.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  have hu := d.collect_price (χ:=χ) h hg hq x X hj hv (h₃.trans d.fit.low)
    he hi' S hS hSi (hc d (r+2*n*b+2)) p
    (fun ho z hz => d.band_choice h hj h₂ hb hf ht hl hi hmax ho p
      (d.stopped_compact hs hy hz.2)) hH hm hh.1 hh.2
  have hσ : 0 < scaling w A (Tangent.Radii.radius N A θ 0) X := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcount : (j:ℝ)+1 ≤ A := by
    rw [←Nat.cast_succ]
    exact (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans (hn d.fit)
  refine Capped.mono (hu.weighted (inv_nonneg.mpr hσ.le) ?_)
    (pulse_envelope (by linarith only [h₂.trans d.fit.low]) hcount hH
      (hA A (h₁.trans d.fit.low)) r hσ)
  filter_upwards [ae_mono (Measure.restrict_mono hSi le_rfl)
    (d.pulse_price (X:=X) hd hs hj hi' p)] with z hz
  have hp := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz.ge) hσ
  rw [← hz,inv_mul_cancel_left₀ hσ.ne',Real.norm_of_nonneg hp]

end Board
end Gauge
end Critical.Shield.Method.Vary
