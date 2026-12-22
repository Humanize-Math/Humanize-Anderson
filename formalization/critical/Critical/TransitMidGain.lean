import Critical.TransitMidSlope

/-! Scale the coupling derivative as the derivative of the variance.
The constants are independent of the two records and of the lifted mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMidGainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




private theorem speed_from_product {g b d T N H : ℝ} (hn : 1 ≤ N) (ht : 3/4*N ≤ T)
    (hg : g*Real.sqrt N ∈ Icc Real.pi (2*Real.pi))
    (hf : |2*g*b*T + g^2*d| ≤ 1152*H) (hH : 0 ≤ H) :
    |2*g*b| * N^2 ≤ 1600*(|d|+N*H) ∧ |b| * N ≤ 800*(|d|+N*H) := by
  have hp := zero_lt_one.trans_le hn
  have h₀ : 0 < T := by linarith only [ht,hp]
  have hg' : 0 < g := pos_of_mul_pos_left (Real.pi_pos.trans_le hg.1) (Real.sqrt_nonneg _)
  have he : g^2*N ≤ 64 :=
    ((le_div_iff₀ hp).mp (variance_window hg hp).2).trans
      (by nlinarith only [Real.pi_pos,Real.pi_le_four])
  have ha := abs_sub (2*g*b*T+g^2*d) (g^2*d)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos h₀,abs_mul (g^2),abs_of_nonneg (sq_nonneg g)] at ha
  have ht' := mul_le_mul_of_nonneg_left ht (abs_nonneg (2*g*b))
  have hx : |2*g*b| * N^2 ≤ 1600*(|d|+N*H) := by
    linarith only [mul_le_mul_of_nonneg_right ((ht'.trans ha).trans
      (add_le_add hf (le_refl _))) hp.le,
      mul_le_mul_of_nonneg_right he (abs_nonneg d),abs_nonneg d,mul_nonneg hp.le hH]
  have hh : 1 ≤ g*N :=
    ((by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans hg.1).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩) hg'.le)
  refine ⟨hx,?_⟩
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*g)] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hh (mul_nonneg (abs_nonneg b) hp.le)]

theorem coupling_gain (e : Ends β D₀ j w y) (d : Window D₀ T (scale j))
    (hb : β ≤ 1) (hm : D₀/scale j ≤ 1/128) (ht : t ∈ Ioo (0:ℝ) 1) :
    let b := couplingAt j w y
    let V := Secant.weight (scale j) (firstChange j w y) (secondChange w y)
    |2*b t*deriv b t| * scale j^2 ≤ 1600*V ∧ |deriv b t| * scale j ≤ 800*V := by
  have ht' := Ioo_subset_Icc_self ht
  have hy := clock_range hb (scale_pos j) (e.time_close ht')
  have hg : couplingAt j w y t * Real.sqrt (scale j) ∈ Icc Real.pi (2*Real.pi) :=
    strength (c := 0) (scale_pos j) hy (d.close _ (e.matrix_close ht'))
  exact speed_from_product (by linarith only [d.large]) hy.1 hg
    (coupling_product e d hb hm ht) (norm_nonneg _)

end Gauge
end Critical.Shield.Method.Vary
