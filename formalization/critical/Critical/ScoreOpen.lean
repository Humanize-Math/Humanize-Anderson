import Critical.ScoreSupply
import Critical.MeterSensorMargin

/-! A strict missing detection persists pointwise along the sequence.
The use of a strict sublevel avoids any assumption on ties. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Room
open Tangent
open VaryMatrix
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

theorem physical_failure (h : s.Room w) (hj : j < s.grid.k) (z : Space Ω)
    (x : UnitTorus) (hf : h.failure j z x) :
    let t := s.grid.t (j+1)
    let r := Real.sqrt t
    Screen.rayleigh h.symbol (Screen.form ((h.stage j).A z)) t (testing (m.width.B*r) x) ≤
      7*(10*q.setup.δ) ∧ (m.probes r).run (h.stage j) h.symbol t
        (m.C*(⌊A⌋₊:ℝ)*r) z x ≤ 2*Frozen.margin m.H := by
  refine Frozen.compare_margin h.symbol (hd₀) q.setup.small (s.grid.pos _) (h.stage j)
    (h.stages hj z j (Nat.lt_succ_self _)).2 _ ?_
  rw [h.decision_pick]
  exact hf

private theorem score_upper {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    {ε K : ℝ} (he : 0 ≤ ε) (hy : score y ≤ K) (h : ∀ i, x i ≤ (1+ε)*y i) :
    score x ≤ score y + ε*(K+1) := by
  refine score_shift x y (fun i => ?_)
  have hu : y i ≤ K+1 := by linarith only [score_lower y i,hy]
  linarith only [h i,mul_le_mul_of_nonneg_left hu he]

variable (h : s.Room w) {b : ℕ → Input} (g : ∀ i, s.Room (b i))

theorem open_failure (hj : j < s.grid.k) (hb : Tendsto b atTop (𝓝 w))
    {z : Space Ω} (hs : Tendsto (fun n => (g n).source.V z) atTop (𝓝 (h.source.V z)))
    {x : UnitTorus} (hx : h.failure j z x) :
    ∀ᶠ n in atTop, (g n).failure j z x := by
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let M := q.setup.potential/s.startTime
  let δ := 10*q.setup.δ
  let X (k : Input) (c : s.Room k) :=
    Screen.rayleigh (decisionMatrix) (Screen.form ((c.stage j).A z)) t (testing (m.width.B*r) x)
  let Y (k : Input) (c : s.Room k) :=
    (m.probes r).run (c.stage j) (decisionMatrix) t (m.C*(⌊A⌋₊:ℝ)*r) z x
  change X w h < 6*δ ∧ Y w h < 2*m.H at hx
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  let D := VaryMatrix.budget t δ M
  have hD : 0 ≤ D := by unfold D VaryMatrix.budget; positivity
  let u (n : ℕ) := max (dist (b n) w) ‖(g n).source.V z - h.source.V z‖
  let e (n : ℕ) := C*u n*D
  have he : Tendsto e atTop (𝓝 0) := by
    have hu := (tendsto_iff_dist_tendsto_zero.mp hb).max (tendsto_iff_norm_sub_tendsto_zero.mp hs)
    simpa only [e,u,max_self,mul_zero,zero_mul] using (hu.const_mul C).mul_const D
  have h₁ : Tendsto (fun n => (1+e n)*X w h) atTop (𝓝 (X w h)) := by
    simpa only [add_zero,one_mul] using (he.const_add 1).mul_const (X w h)
  have h₂ : Tendsto (fun n => Y w h + e n*(2*m.H+1)) atTop (𝓝 (Y w h)) := by
    simpa only [zero_mul,add_zero] using (he.mul_const (2*m.H+1)).const_add (Y w h)
  filter_upwards [h₁.eventually (gt_mem_nhds hx.1),h₂.eventually (gt_mem_nhds hx.2)]
    with n hr hv
  have hu : 0 ≤ u n := le_trans dist_nonneg (le_max_left _ _)
  have hw : u n ≤ C*u n := le_mul_of_one_le_left hu hC
  have he : 0 ≤ C*u n := hu.trans hw
  have hf := mul_nonneg he hD
  have h₀ (i k) := ((g n).matrix_dist h i k).trans (le_max_left _ _ :
    dist (b n) w ≤ u n)
  have hb : ‖((g n).stage j).V z - (h.stage j).V z‖ ≤ C*u n :=
    hc z (g n).cube h.cube (g n).source h.source rfl rfl
      ((g n).stages hj.le z) (h.stages hj.le z) hu h₀ (le_max_right _ _)
  have hh := h.stages hj z j (Nat.lt_succ_self _)
  have hg := (g n).stages hj z j (Nat.lt_succ_self _)
  have hup := Frozen.compare_fixed hd q.setup.small ht (g n).cube h.cube ((g n).kinetic_stage j)
    (h.kinetic_stage j) hh.2 he (fun i k => (h₀ i k).trans hw)
    ((g n).decision_pick.trans h.decision_pick.symm) hb hh.1
  have hlo := Frozen.compare_fixed hd q.setup.small ht h.cube (g n).cube (h.kinetic_stage j)
    ((g n).kinetic_stage j) hg.2 he (fun i k => by rw [abs_sub_comm]; exact (h₀ i k).trans hw)
    (h.decision_pick.trans (g n).decision_pick.symm) (by rwa [norm_sub_rev]) hg.1
  have hh' := (Frozen.above (hd₀) q.setup.small h.symbol).lower ht hh.2
  have hg' := (Frozen.above (hd₀) q.setup.small (g n).symbol).lower ht hg.2
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick,
    show matrixHeat (g n).data.G (g n).cube = (g n).symbol from rfl, (g n).decision_pick] at hup hlo
  rw [h.decision_pick] at hh'
  rw [(g n).decision_pick] at hg'
  refine ⟨(hup.rayleigh ht hf hg' _ _).trans_lt hr,?_⟩
  apply lt_of_le_of_lt _ hv
  unfold Y Probes.run
  exact score_upper _ _ hf hx.2.le (fun i => hlo.relative ht hd hf hh' _ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
