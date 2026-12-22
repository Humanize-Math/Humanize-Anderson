import Critical.FastClampMesh
import Critical.TransitArcPrefixTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

theorem prefix_duration (g : v.Shot y) (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) (r : ℝ) :
    let S := v.prefixTable y p z c k i r
    S.time S.n - S.time 0 ≤ 3*scale j := by
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _),
    if_pos (Nat.zero_le _)]
  exact (sub_le_sub_right (g.arc.2.trans (v.grid.log_terminal _)) _).trans v.travel_time

theorem Fine.at_prefix (h : Fine β M₀ (K/2) A N δ) (e : Ends β M₀ j p z)
    (hi : i < k) (hl : N ≤ scale j) (g : v.Shot y) :
    Geometry (v.prefixTable y p z c k i r) (anchor p z k i)
      (normalizedDirection N j p z k) N (net β M₀/N) := by
  have hh : Geometry (v.physicalTable p z c k i r) (anchor p z k i)
      (normalizedDirection N j p z k) N (net β M₀/N) := h.at_mesh e hi hl
  have ht : radiusTime ((v.prefixTable y p z c k i r).time (v.prefixTable y p z c k i r).n)
      ≤ radiusTime (v.grid.logPoint v.grid.k) := by
    simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
    unfold radiusTime
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (g.arc.2.trans (v.grid.log_terminal _))) 2
  refine ⟨hh.positive,hh.small,hh.bounded,ht.trans hh.edge,
    (add_le_add_right (Real.sqrt_le_sqrt ht) _).trans hh.size,?_,hh.direction⟩
  intro l hl'
  change l < v.grid.firstFace y + 1 at hl'
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl') with hr|rfl
  · simp only [Meter.Table.duration,prefixTable,Meter.Table.stop,if_pos hr.le,
      if_pos (Nat.succ_le_of_lt hr)]
    exact mesh_step v.grid (hr.trans_le g.bound)
  simp only [Meter.Table.duration,prefixTable,Meter.Table.stop,if_pos le_rfl,
    if_neg (Nat.not_succ_le_self _)]
  rcases g.bound.eq_or_lt with he|hl'
  · have hy : y ≤ v.grid.logPoint (v.grid.firstFace y) :=
      (g.arc.2.trans (v.grid.log_terminal _)).trans_eq (congrArg _ he.symm)
    exact (sub_nonpos.mpr hy).trans zero_le_one
  exact (sub_le_sub_right g.arc.2 _).trans (mesh_step v.grid hl')

end Gauge
end Critical.Shield.Method.Vary
