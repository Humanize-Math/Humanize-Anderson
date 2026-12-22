import Critical.TransitFlatActive
import Critical.TransitArcPrefixTiles

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixAlarmInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 96000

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



def AlarmWindow (β B A : ℝ) : Prop :=
  1 ≤ A ∧ 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20

theorem alarm_windows (hb : 0 < β) (B : ℝ) : ∀ᶠ A in atTop, AlarmWindow β B A := by
  let U := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*U/β)] with A hA hU
  refine ⟨hA,?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm _ 20,mul_comm β]
  exact (div_le_iff₀ hb).mp hU

theorem labels_sparse (h : AlarmWindow β B N)
    (hi : MeanPath.Interior (s.sample x) P R u) (hx : Trajectory.Body.Safe β J N x)
    (hh : s.Room (-N,x,0)) {n : ℕ} (hn : n < s.grid.k) (l : Fin (s.grid.tiles n).n) :
    (law₀).real (s.labels x n l) ≤ Real.exp (-β*N) := by
  rw [s.labels_prob]
  exact active_at_base hi hx hh h.1 h.2 le_rfl _ hn l

theorem prefix_alarm (h : AlarmWindow β B (scale j)) (g : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : n < v.grid.firstFace y) :
    ∀ᶠ u in 𝓝 r, ∀ l, (law₀).real (v.labels (physicalLine j p z c k i u) n l) ≤
      Real.exp (-β*scale j) := by
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu l
  have hx := segment_mem hi hu
  have hb : β ≤ 1 := by linarith only [q.short]
  have he := e.safe w hb hT (lt_add_one T) (_,_) ⟨hx,Ioo_subset_Icc_self (hd _ hx).1⟩
  have hh := v.room_end he.toInside ((e.matrix_close hx).trans (w.small.trans hs))
  exact v.labels_sparse h (hd _ hx).2 he hh (hn.trans_le g.bound) l

end Gauge
end Critical.Shield.Method.Vary
