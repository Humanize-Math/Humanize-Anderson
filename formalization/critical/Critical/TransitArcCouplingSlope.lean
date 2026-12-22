import Critical.FastWaveInput
import Critical.TransitMidGain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem line_slope_rate {b d U V h : ℝ} (hn : 0 < N) (hl : N ≤ M)
    (hu : N*U ≤ M*V) (hw : 0 < h*V) (hh : 0 < h)
    (hb : 1 ≤ b*Real.sqrt M) (he : |2*b*d| * M^2 ≤ 1600*U) :
    |(h*V/N)⁻¹*(d*h)| ≤ 800/Real.sqrt N := by
  have hm := hn.trans_le hl
  have hs := Real.sqrt_pos.mpr hm
  have hp : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hb) hs.le
  have hd : (|d| * Real.sqrt M)*M ≤ 800*U := by
    have hg : Real.sqrt M ≤ b*M := by
      calc
        _ ≤ b * Real.sqrt M * Real.sqrt M := le_mul_of_one_le_left hs.le hb
        _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hm.le]
    rw [abs_mul,abs_of_pos (show 0 < 2*b by positivity)] at he
    linarith only [he,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
      (abs_nonneg d)) hm.le]
  have hr : N*(|d| * Real.sqrt N) ≤ 800*V := by
    apply le_of_mul_le_mul_right _ hm
    have hx := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (abs_nonneg d)) hm.le
    linarith only [mul_le_mul_of_nonneg_left (hx.trans hd) hn.le,hu]
  rw [abs_mul,abs_of_pos (inv_pos.mpr (div_pos hw hn)),abs_mul,abs_of_pos hh,
    le_div_iff₀ (Real.sqrt_pos.mpr hn),mul_assoc,inv_mul_le_iff₀ (div_pos hw hn),
    div_mul_eq_mul_div,le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hr hh.le]

theorem segment_interior (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    segmentAt k i r ∈ Ioo (0:ℝ) 1 := by
  have h : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have he : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  rw [segmentAt,GridLine.part,← div_eq_mul_inv]
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr.1) h,
    (div_lt_one h).mpr ((add_lt_add_left hr.2 _).trans_le he)⟩

theorem line_slope (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hb : β ≤ 1) (hm : D₀/scale j ≤ 1/128) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 0 < N) (hl : N ≤ scale j) (hw : 0 < Meter.arcWeight N j p z k) :
    |(Meter.arcWeight N j p z k / N)⁻¹*lineSlope j p z k i r| ≤ 800/Real.sqrt N := by
  let t := segmentAt k i r
  have ht := segment_interior hi hr
  have ht' := Ioo_subset_Icc_self ht
  have hg : couplingAt j p z t * Real.sqrt (scale j) ∈ Icc Real.pi (2*Real.pi) :=
    strength (c := 0) (scale_pos j) (clock_range hb (scale_pos j) (e.time_close ht'))
      (w.close _ (e.matrix_close ht'))
  have hh : 0 < GridLine.part k := inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))
  have hd : lineSlope j p z k i r =
      deriv (couplingAt j p z) t * GridLine.part k := by
    exact (((e.coupling_smooth w hb ht').1.differentiableAt le_rfl).hasDerivAt.comp r
      (segment_derivative k i r)).deriv
  rw [hd]
  refine line_slope_rate hn hl ?_ hw hh ((by linarith only [Real.two_le_pi] :
    1 ≤ Real.pi).trans hg.1) (coupling_gain e w hb hm ht).1
  unfold Secant.weight firstChange secondChange
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg
    (Record.Box.clock j z - Record.Box.clock j p))]

end Gauge
end Critical.Shield.Method.Vary
