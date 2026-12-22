import PaperAlignment.SecantFrame

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantGeometryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

theorem Observation.duration (h : v.Observation y) (hj : l₁ < v.grid.firstFace y+1) :
    v.stopLog y (l₁+1) - v.stopLog y l₁ ≤ 1 := by
  have he := Nat.le_of_lt_succ hj
  rw [stopLog,stopLog,if_pos he]
  by_cases ha : l₁+1 ≤ v.grid.firstFace y
  · rw [if_pos ha]
    exact mesh_step v.grid (Nat.lt_of_succ_le (ha.trans h.bound))
  rw [if_neg ha]
  have hh : l₁ = v.grid.firstFace y := by omega
  rw [hh]
  rcases h.bound.eq_or_lt with h₀|h₀
  · have hb := h.arc
    rw [h₀,v.grid.last_arc] at hb
    rw [h₀,mem_singleton_iff.mp hb,sub_self]
    norm_num
  exact (sub_le_sub h.arc.2 le_rfl).trans (mesh_step v.grid h₀)

theorem Observation.total (h : v.Observation y) (hl : L ≤ 2*N) :
    v.stopLog y (v.grid.firstFace y+1) - v.stopLog y 0 ≤ 6*N := by
  have he : y ≤ v.grid.logPoint v.grid.k := by
    rcases h.bound.eq_or_lt with h₀|h₀
    · have hb := h.arc
      rw [h₀,v.grid.last_arc] at hb
      exact (mem_singleton_iff.mp hb).le
    exact h.arc.2.trans (v.grid.logPoint_mono h₀)
  simp only [stopLog,not_le.mpr (Nat.lt_succ_self _),if_false,Nat.zero_le,if_true]
  linarith only [v.travel_time,he,hl]

theorem Observation.geometry (h : v.Observation (-N/100))
    (hf : Fine (1/100) (Real.sqrt N) K A N δ)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hl : N ≤ L) (c : ℝ → ℝ) (u : ℝ) :
    Geometry (v.stripTable (-N/100) p z c k i u) (chordAnchor p z k i)
      (secantDirection N p z k) N (net (1/100) (Real.sqrt N)/N) := by
  have hn := hf.positive
  have he : Real.exp (-N/100) ≤ 1/((1/100)*N) := by
    rw [neg_div,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith only [Real.add_one_le_exp (N/100)])
  have h₀ := (v.strip_terminal p z (-N/100) u c k i).1
  refine ⟨hn,div_le_div_of_nonneg_right ?_ hn.le,hf.small,?_,?_,fun _ hj => h.duration hj,
    secantDirection_bound hn _ _ _⟩
  · unfold net
    linarith only [abs_nonneg (Real.sqrt N)]
  · rw [h₀]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (he.trans (one_div_le_one_div_of_le (by norm_num) hf.decay)) 2).trans (by norm_num)
  rw [h₀,radiusTime,Real.sqrt_sq (Real.exp_pos _).le,net,add_div,add_div,div_div]
  have hm := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans
    ((Chord.allowance_norm v.pos).le.trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hl)))
  refine add_le_add (he.trans (le_add_of_nonneg_left (by positivity))) (hm.trans_eq ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg N)]
  exact (div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne').mpr (by
    rw [one_mul,←sq,Real.sq_sqrt hn.le])

end Gauge
end Critical.Shield.Method.Vary
