import Critical.TransitFlatEdgeRMS
import Critical.TransitFlatRMSFourth
import Critical.TransitFlatFourthBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeFourthBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Room



open Outer.Residual
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

def EdgeFourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ (g : Gauge W φ m B A) {J R R₀ u : ℝ} {x : State}
    (h : g.Room (-A,x,0)) {i j : ℕ} (hj : j ≤ g.grid.k)
    (hy : -β*A ∈ g.grid.arc j), i < g.grid.k → g.grid.logPoint (i+1) = -β*A →
    Trajectory.Body.Safe β J A x → MeanPath.Interior (g.sample x) P R u →
    5*R ≤ R₀ → Reset.Available W φ m B J R₀ A →
    TerminalFourth ν₀ (fun z => smear g i (h.edgeVector hj hy z)) (Real.exp (β/8*A))

theorem edge_fourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100) :
    ∀ᶠ A in atTop, EdgeFourth W φ m B A := by
  have hp := q.beta
  have he : Tendsto (fun A : ℝ => 24*Real.sqrt (Real.exp (-2*β*A))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -2*β < 0 by linarith))).sqrt.const_mul 24
    simpa only [Real.sqrt_zero,mul_zero] using hh
  filter_upwards [Reset.smoothed_fourth_budget hp hb,he.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with A hh he
  intro g J R R₀ u x h i j hj hy hi ht hx hg hr hm
  have eq : g.grid.t (i+1) = Real.exp (-2*β*A) := by
    rw [← min_eq_left (show i+1 ≤ g.grid.k from hi),← g.grid.logPoint_time,ht,
      RealAxis.HeatSymbol.time,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have et : radiusTime (-β*A) = g.grid.t (i+1) := by
    rw [← ht,radiusTime,Mesh.logPoint,min_eq_left hi,
      Real.exp_log (Real.sqrt_pos.mpr (g.grid.pos _)),Real.sq_sqrt (g.grid.pos _).le]
  have hs : (g.sample x).τ ≤ 9*g.grid.t (i+1) := by
    have ht : (g.sample x).τ = g.grid.t 0 :=
      (g.mesh x).start.symm.trans (congrFun (g.mesh_indices x).2.symm 0)
    rw [ht,g.grid.start]
    exact (g.grid.first (i+1) hi).trans (le_mul_of_one_le_left (g.grid.pos _).le (by norm_num : (1:ℝ) ≤ 9))
  have hk := g.grid.unit _ hi
  have hn := g.rolling_good.2.1.1
  have hn' : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast; linarith only [g.large]))
  have hl : g.grid.t (i+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos hn)).mpr (by rw [one_mul]; exact hk.trans (one_le_pow₀ hn'))
  rw [← eq] at he
  have hgood := h.edge_rms hj hy hx hg hr hm (g.grid.pos _) hs he
  refine hgood.smoothed_fourth (g.grid.pos _) hn hl (h.edge_meas hj hy)
    (h.edge_norm hj hy (et.le.trans hk)) ?_
  rw [eq]
  exact hh _ (Nat.cast_nonneg _) (Nat.floor_le g.pos.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
