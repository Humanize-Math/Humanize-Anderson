import Critical.TransitArcMassSegment
import Critical.TransitArcCellNatural

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {d u₀ u₁ : ℝ}

theorem ShortMass.deriv_bound (h : v.ShortMass D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hf : DifferentiableAt ℝ (fun t => c (segmentAt k i t)) r) :
    massWeight (scale j) * |deriv (fun t => c (segmentAt k i t)) r| ≤
      C*(GridLine.part k*naturalSize j p z) := by
  let a := segmentAt k i
  let M := Secant.weight (scale j) (firstChange j p z) (secondChange p z)
  have he : Continuous (fun t => |a t-a r| * M) := by
    exact ((segment_cont i k).sub continuous_const).abs.mul continuous_const
  have he' : |a r-a r| * M < Real.exp (-(3*κ)*scale j) := by
    rw [sub_self,abs_zero,zero_mul]
    exact Real.exp_pos _
  have hh := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).abs.const_mul (massWeight (scale j))
  refine le_of_tendsto hh ?_
  have hd' : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  filter_upwards [hd'.filter_mono nhdsWithin_le_nhds,
    (he.continuousAt.eventually (gt_mem_nhds he')).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu hm hu'
  have hn : 0 < |u-r| := abs_pos.mpr (sub_ne_zero.mpr (show u ≠ r from hu'))
  have hb := h.local_bound e w ht hc hd (segment_mem hi (Ioo_subset_Icc_self hr))
    (segment_mem hi hu) hm.le
  have ha : |segmentAt k i u-segmentAt k i r| = |u-r| * GridLine.part k := by
    rw [segmentAt,segmentAt,← sub_mul,add_sub_add_left_eq_sub,abs_mul,
      abs_of_nonneg (by unfold GridLine.part; positivity : 0 ≤ GridLine.part k)]
  rw [ha] at hb
  rw [slope_def_field,abs_div,← mul_div_assoc,div_le_iff₀ hn]
  exact hb.trans_eq (by ring)

theorem naturalSize_part (hn : 0 < N) (hl : N ≤ scale j) (p z : Record.Box) (k : ℕ) :
    GridLine.part k*naturalSize j p z ≤ Meter.arcWeight N j p z k/N := by
  have he : |firstChange j p z|/scale j ≤ |firstChange j p z|/N :=
    div_le_div_of_nonneg_left (abs_nonneg _) hn hl
  have hk : 0 ≤ GridLine.part k := by unfold GridLine.part; positivity
  unfold naturalSize
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hk).trans_eq ?_
  change _ = GridLine.part k*(|firstChange j p z|+N*‖secondChange p z‖)/N
  rw [mul_div_assoc,add_div,mul_comm N, mul_div_cancel_right₀ _ hn.ne',add_comm]

end Gauge
end Critical.Shield.Method.Vary
