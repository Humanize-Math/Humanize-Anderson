import Critical.FastGrowthClosing
import Critical.FastMeterGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastGrowthMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Meter.Trace.Growth
variable {β' Q τ : ℝ} {d : Setup β'}

theorem mesh_step (g : Mesh d Q τ) (hi : i < g.k) :
    g.logPoint (i+1)-g.logPoint i ≤ 1 := by
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hi,min_eq_left hi.le,
    sub_le_iff_le_add,Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (g.pos _))]
  have hh : 1+d.g ≤ 2 := by linarith only [d.small,d.step]
  have hu : g.t (i+1) ≤ 2*g.t i := (g.step i hi).2.trans
    (mul_le_mul_of_nonneg_right hh (g.pos i).le)
  rw [Real.exp_add,Real.exp_log (Real.sqrt_pos.mpr (g.pos _))]
  refine le_trans (b := 2*Real.sqrt (g.t i)) ?_
    (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.sqrt_nonneg _))
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (g.pos i).le]
  exact ⟨by positivity,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (g.pos i).le)⟩

def net (β M : ℝ) := 1+1/β+|M|

structure Fine (β M K A N δ : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ N
  decay : 4 ≤ β*N
  small : net β M/N ≤ 1
  price : loss A K*(net β M/N) ≤ N^(-δ)

theorem sufficient (hβ : 0 < β) (M K A : ℝ) (hd : δ < 1) :
    ∀ᶠ N in atTop, Fine β M K A N δ := by
  have he : Tendsto (fun n : ℝ => loss A K*net β M*n^(-(1-δ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).const_mul (loss A K*net β M)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/β),
    eventually_ge_atTop (net β M),he.eventually (gt_mem_nhds zero_lt_one)] with N hn hb hm hh
  have hp := zero_lt_one.trans_le hn
  refine ⟨hp,hn,(div_le_iff₀' hβ).mp hb,(div_le_one hp).mpr hm,?_⟩
  have hu := mul_le_mul_of_nonneg_right hh.le (by positivity : 0 ≤ N^(-δ))
  rw [mul_assoc,← Real.rpow_add hp,show -(1-δ)+ -δ = -1 by ring,Real.rpow_neg_one,one_mul] at hu
  rwa [div_eq_mul_inv,←mul_assoc]

theorem Fine.at_mesh (h : Fine β M₀ (K/2) A N δ) (e : Ends β M₀ j p z)
    (hi : i < k) (hl : N ≤ scale j) :
    Geometry (v.physicalTable p z c k i r) (anchor p z k i)
      (normalizedDirection N j p z k) N (net β M₀/N) := by
  have hp := h.positive
  have hb := q.beta
  have he : radiusTime (v.grid.logPoint v.grid.k) = Real.exp (-(β*scale j))^2 := by
    unfold radiusTime Mesh.logPoint
    rw [min_self,Real.exp_log (Real.sqrt_pos.mpr (v.grid.pos _)),Real.sq_sqrt (v.grid.pos _).le,
      v.grid.stop,sq,←Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (-(β*scale j)) ≤ 1/(β*N) := by
    rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (mul_pos hb hp),one_mul,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hl hb.le,Real.add_one_le_exp (β*scale j)]
  refine ⟨hp,div_le_div_of_nonneg_right ?_ hp.le,h.small,?_,?_,fun n hn => mesh_step v.grid hn,
    normalizedDirection_bound hp j p z k⟩
  · unfold net
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/β)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · change radiusTime (v.grid.logPoint v.grid.k) ≤ 1/8
    rw [he]
    have hh : Real.exp (-(β*scale j)) ≤ 1/4 :=
      he'.trans (one_div_le_one_div_of_le (by norm_num) h.decay)
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans (by norm_num)
  change Real.sqrt (radiusTime (v.grid.logPoint v.grid.k))+‖anchor p z k i‖ ≤ net β M₀/N
  rw [he,Real.sqrt_sq (Real.exp_pos _).le,net,add_div,add_div,div_div]
  have hm := (at_node e hi).trans ((div_le_div_of_nonneg_right (le_abs_self _) v.pos.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hp hl))
  exact add_le_add (he'.trans (le_add_of_nonneg_left (by positivity))) hm

end Gauge
end Critical.Shield.Method.Vary
