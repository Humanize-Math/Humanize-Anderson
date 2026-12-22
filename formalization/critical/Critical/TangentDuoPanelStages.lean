import Critical.TangentDuoPanelOrigin
import Critical.TangentDuoSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelStagesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelStagesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelStagesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.safe h ((level) (i+1)))


/-- Use the unscaled noise response at the first few levels.  At later levels
the earlier empty annulus supplies the tested state. -/
def PanelStages (i : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (t f n : ℕ) (u₀ c : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l, ∀ hl : l ∈ b.faces i,
    (s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t 0 ∧
      Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 256 (fun z => a • (b.terminalMotion (i+1) X).response l z)
        (Real.exp (A/25600)*H/s.startTime)) ∨
    (A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) ∧
      h.FrozenTickets ((Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound)
        f n t u₀ c H 1 ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) E v (b.earlierJet (i+1) X v a l))

theorem panel_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hw : FrozenPrepared W φ m B (c+26))
    (hχ : 0 < χ) (t f n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → CommonDecision h →
      ∀ {i}, i < b.grid.part.count →
      ∀ {X : Column} {v : Input} {a H u₀ : ℝ} {E : Set (ℕ → Ω)}, 0 ≤ H →
      shortSize s v ≤ A^9*H → b.PanelWide (i+1) X v a H c →
      PanelSurvey h (f+2+2*(4*n)) n u₀ χ c E →
      b.PanelStages i X v a H (t+Even.offsetDegree χ A) f n u₀ c E →
      b.PanelRates i X v a H := by
  obtain ⟨b₀,K₀,C₀,hb₀,hw⟩ := hw
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  let o := f+2+2*(4*n)
  filter_upwards [Gauge.account W φ m B, Board.power_small,
    eventually_ge_atTop (sensorCost q K), terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,
    Room.width_moment (by decide : 0 < 256) W φ m hB, price_uniform_eventually (o+o*r+9+7),
    hw o n, panel_buffer (W:=W) (B:=B) m φ hχ, Room.flexible_prices W φ m B hχ t n hf]
    with A ha hsmall hK hp' hwidth hcost hz hbuffer hprice
  intro s w h θ D₀ b hA hg hd i hi X v a H u₀ E hh hv hwide hs hst l hl
  have hp₁ := hp' s
  refine b.panel_fill hwide hl hp₁ (hK.trans (by linarith only [Real.add_one_le_exp A]))
    (ha s) hsmall hs.measurable hs.tail ?_
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hk := (s.flat_shot b.grid (i+1)).bound
  rcases hst l hl with ⟨ht,hu⟩ | ⟨ht,hu⟩
  · exact b.fresh_observation hs hd hl ht hp₁ hg hh hK (hr (hℓ.trans_le hk) ht)
      hv (hwidth _ b.room hA) hu (hcost hh)
  obtain ⟨ε,D,κ,o',hε,hw'⟩ := hz s
  have hv₁ : 1*‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H := by
    rw [one_mul]
    exact (norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hwide.1)))
  have he := b.terminal_levels (show i+1 ≤ b.grid.part.count from hi)
  change s.grid.firstFace (b.grid.atTime (i+1)) ≤
    s.grid.firstFace (b.grid.atTime b.grid.part.count) at he
  rw [b.grid.last] at he
  have hguard := hprice h hℓ hk Measure.restrict_le_self zero_lt_one hh hv₁
    ht hε hb₀ le_rfl hw' hs.measurable
    (.of_forall fun z hz j hj => hs.compact z hz j (hj.trans he))
    (fun j hj => hs.cells j (hj.trans_le he)) (hbuffer b hl) hu
  simpa only [one_mul] using hguard

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

