import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShapeTableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time

theorem prefix_shape (allow : ShapeAllowance β A) (g : v.Shot y) (hy : y ≤ -β*scale j)
    (hπ : 2*Real.pi ≤ β*scale j)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    let b := v.prefixTable y p z c k i r
    let a := anchor p z k i
    ∀ u ∈ Icc (0:ℝ) 1, ∀ l m,
      |Meter.cosine (Meter.mean law₀ (Meter.energy (b.d b.n) (b.t b.n) a u)) l m| ≤ ‖a‖*A := by
  have ht := prefix_time (v:=v) hy p z c k i r
  have hb := prefix_safe g e w hT hs hd hi hr
  have hu := segment_mem hi (Ioo_subset_Icc_self hr)
  have hv := e.safe w (by linarith only [q.short]) hT (lt_add_one T) (_,_) ⟨hu,
    Ioo_subset_Icc_self (hd _ hu)⟩
  have h : v.Room (-(scale j),physicalLine j p z c k i r,0) :=
    v.room_end hv.toInside (hv.small.trans hs)
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at hb ht ⊢
  refine allow h.cube (h.principal_gridPhase _) ?_ hb ht (shape_frequency hy hπ)
  intro z'
  change Decay.Prepared ((v.gridPhase (v.grid.firstFace y) (physicalLine j p z c k i r)).V z') _ _
  rw [h.gridPhase_eq]
  have hw : 0 < τ (-y) := RealAxis.HeatSymbol.time_pos _
  intro ψ k hψ hk
  exact h.prior_prepared g.bound g.arc (Real.sqrt_pos.mpr hw) (Real.sq_sqrt hw.le).symm z' hψ hk

end Gauge
end Critical.Shield.Method.Vary
