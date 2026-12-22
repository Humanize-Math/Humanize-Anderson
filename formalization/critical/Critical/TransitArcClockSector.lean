import Critical.TransitArcClockWindow
import Critical.TransitArcClockScalar
import Critical.TransitArcPrefixTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcClockSectorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


variable {S : Meter.Table Ω} {μ : Measure Ω} {Z ε H : ℝ}

structure TerminalBands (μ : Measure Ω) (b : Meter.Table Ω) (a : Coordinates.Kinetic)
    (Z N D ξ ε H β : ℝ) where
  size : 512/β ≤ D
  width : ε+1024*H ≤ D*N^ξ
  α : ℝ
  γ : ℝ
  price : Meter.shellConstant*α ≤ D*N^ξ
  fee : Meter.shellConstant*γ ≤ D*N^(2*ξ)*(Z/N)
  band : Meter.BandBounds μ (b.d b.n) (b.t b.n) a (b.P b.n) N α γ

theorem TerminalBands.sector (h : TerminalBands μ S a Z N D₀ ξ ε H β)
    (hb : 0 < β) (hu : β ≤ 1) (hw : ClockWindow β D₀ K δ ξ M₀ N)
    (he : ε ≤ N^(-δ)) (ha : ‖a‖ ≤ net β M₀/N)
    (hv : 1 ≤ N*(S.data μ a L Z N).b S.n ∧ N*(S.data μ a L Z N).b S.n ≤ 256/β) :
    Nonempty (Sector μ S a Z N D₀ ξ ε H) := by
  obtain ⟨hc,hm⟩ := hw.cost _ ha
  have hd : 2 ≤ D₀ := le_trans ((le_div_iff₀ hb).mpr (by linarith only [hu])) h.size
  have hh : 1/D₀ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hd
  have hh' : 256/β ≤ D₀/2 := by
    rw [div_le_iff₀ hb]
    linarith only [(div_le_iff₀ hb).mp h.size]
  refine ⟨⟨?_,?_,?_,h.width,h.α,h.γ,h.price,h.fee,h.band⟩⟩
  · exact le_trans (show 1/D₀ + Meter.firstCost D₀ N ξ a ≤ 1 by linarith only [hh,hc]) hv.1
  · exact (add_le_add hv.2 hc).trans (by linarith only [hh',hd])
  exact (add_le_add_right (add_le_add_left he ‖a‖) _).trans hm

theorem prefix_clock (hB : 0 < B) (hy : y ≤ -β*scale j)
    (h : 1+Real.log (8*(2+1+B+1))/2 ≤ β*scale j/4)
    (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) (r : ℝ) :
    let S := v.prefixTable y p z c k i r
    S.time S.n - S.time 0 ≤ (1-3*β/4)*scale j := by
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _),
    if_pos (Nat.zero_le _)]
  change y - v.grid.logPoint 0 ≤ _
  linarith only [v.grid_origin hB,h,hy]

end Gauge
end Critical.Shield.Method.Vary
