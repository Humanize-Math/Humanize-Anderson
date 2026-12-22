import PaperAlignment.CommonPhiVaryRates

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryRoomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

def enlarged (C : ℝ) := 1 + |Tangent.cost C| + 184*(1+C)
theorem enlarged_pos (hC : 0 ≤ C) : 0 < enlarged C := by unfold enlarged; positivity

theorem velocity_global (hC : 0 ≤ C) (hn : 0 < n) {q : ℝ} (hq : q*n ≤ 64)
    (hv : ‖v.2.2‖ ≤ 184*(1+C)*q*n^(-1/200:ℝ)) :
    slope v ∈ SpeedLimit n (enlarged C) := by
  refine ⟨rfl,rfl,?_⟩
  have hh : q ≤ 64/n := (le_div_iff₀ hn).mpr hq
  have hc : 184*(1+C) ≤ enlarged C := le_add_of_nonneg_left (by positivity)
  exact hv.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 184*(1+C))).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity))

theorem rates_near (hC : 0 ≤ C) (hn : 0 < n) {z : Args} (hq : 0 < z.1.2.2.1)
    (hz : Real.sqrt (G (0,0,z.2)).det ≠ 0)
    (hc : |v.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n)
    (hb : |v.2.1 + drift z| ≤ Tangent.cost C*z.1.2.2.1^2*n^(-1/200:ℝ))
    (hv : ‖v.2.2‖ ≤ 184*(1+C)*z.1.2.2.1*n^(-1/200:ℝ)) :
    ∀ᶠ y in 𝓝 z, slope v ∈ Rates n θ (enlarged C) y := by
  have hk : Tangent.cost C < enlarged C := by
    unfold enlarged
    linarith only [hC,le_abs_self (Tangent.cost C)]
  have he : 184*(1+C) < enlarged C := by
    unfold enlarged
    linarith only [abs_nonneg (Tangent.cost C)]
  have hb' : |v.2.1 + drift z| < biasRate n (enlarged C) z :=
    hb.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk
      (sq_pos_of_pos hq)) (by positivity))
  have hv' : ‖v.2.2‖ < amplitudeRate n (enlarged C) z :=
    hv.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he hq) (by positivity))
  have hf : ContinuousAt (fun y : Args => |v.2.1 + drift y|) z :=
    ((continuous_const : Continuous (fun _ : Args => v.2.1)).continuousAt.add (drift_cont hz)).abs
  have hg : Continuous (biasRate n (enlarged C)) := by unfold biasRate;fun_prop
  have hh : Continuous (amplitudeRate n (enlarged C)) := by unfold amplitudeRate;fun_prop
  filter_upwards [hf.tendsto.eventually_lt (hg.tendsto z) hb',
    (hh.tendsto z).eventually (lt_mem_nhds hv')] with y hy h
  exact ⟨hc,hy.le,h.le⟩

end MovingCap
end Critical.Shield.Prescribed
