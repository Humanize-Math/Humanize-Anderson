import Critical.TransitArcCouplingSlope
import PaperAlignment.SecantLine

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

theorem secant_product (e : Chord.Ends β D₀ L p z) (d : Window D₀ T L)
    (hb : β ≤ 1) (hm : D₀/L ≤ 1/128) (ht : t ∈ Ioo (0:ℝ) 1) :
    let b := Chord.couplingAt p z
    |2*b t*deriv b t * Chord.clockAt p z t + (b t)^2 * (clock z-clock p)| ≤
      1152*‖(kinetic z-kinetic p)‖ := by
  intro b
  let F (u : ℝ) := b u^2 * Chord.clockAt p z u
  have he (u) (hu : u ∈ Icc (0:ℝ) 1) :
      F u = 2*Real.pi^2 * root (Chord.mat p z u) := by
    have hc : 0 < Chord.clockAt p z u :=
      lt_of_lt_of_le (by have := e.pos; positivity)
        (clock_range hb (e.pos) (e.time_close hu)).1
    have hs : 0 < root (Chord.mat p z u) :=
      lt_trans (by norm_num) (d.close _ (e.matrix_close hu)).1
    unfold F b Chord.couplingAt
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hc.ne']
  have ht' := Ioo_subset_Icc_self ht
  have hg := ((e.coupling_smooth d hb ht').1.differentiableAt le_rfl).hasDerivAt
  have hx : HasDerivAt (Chord.clockAt p z) ((clock z-clock p)) t := by
    simpa only [one_mul,Chord.clockAt] using
      (((hasDerivAt_id' t).mul_const ((clock z-clock p))).const_add (clock p))
  have hd : HasDerivAt F (2*b t*deriv b t * Chord.clockAt p z t + (b t)^2 * (clock z-clock p)) t := by
    convert (hg.pow 2).mul hx using 1
    norm_num [b]
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)
  apply le_of_tendsto hs.abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
    with u hu hu'
  have hu₀ := Ioo_subset_Icc_self hu'
  let a := Chord.mat p z t
  let c := Chord.mat p z u
  have ha : ‖a‖ ≤ 1/128 := (e.matrix_close ht').trans hm
  have hc : ‖c‖ ≤ 1/128 := (e.matrix_close hu₀).trans hm
  have H := TwoLoop.Physical.root_lipschitz
    (cube (0,0,a) (show ‖a‖ ≤ 1/32 by linarith only [ha]))
    (show ‖c-a‖ ≤ 1/64 by linarith only [ha,hc,norm_sub_le c a])
    (Q := G (0,0,c)) (fun k l => by
      rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
      exact norm_le_pi_norm (c-a) _)
  have heq : ‖c-a‖ = |u-t| * ‖(kinetic z-kinetic p)‖ := by
    rw [show c = Chord.mat p z u from rfl,show a = Chord.mat p z t from rfl,Chord.mat,Chord.mat,
      add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  have hr : |root c - root a| ≤ 36*‖c-a‖ := H.2
  rw [heq] at hr
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (mem_Ioi.mp hu).ne')),
    he u hu₀,he t ht',← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi^2)]
  have hπ : 2*Real.pi^2 ≤ 32 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
  exact (mul_le_mul hπ hr (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem speed_of_secant_product {g b d T N H : ℝ} (hn : 1 ≤ N) (ht : 3/4*N ≤ T)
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

theorem secant_gain (e : Chord.Ends β D₀ L p z) (d : Window D₀ T L)
    (hb : β ≤ 1) (hm : D₀/L ≤ 1/128) (ht : t ∈ Ioo (0:ℝ) 1) :
    let b := Chord.couplingAt p z
    let V := Secant.weight L ((clock z-clock p)) ((kinetic z-kinetic p))
    |2*b t*deriv b t| * L^2 ≤ 1600*V ∧ |deriv b t| * L ≤ 800*V := by
  have ht' := Ioo_subset_Icc_self ht
  have hy := clock_range hb (e.pos) (e.time_close ht')
  have hg : Chord.couplingAt p z t * Real.sqrt L ∈ Icc Real.pi (2*Real.pi) :=
    strength (c := 0) (e.pos) hy (d.close _ (e.matrix_close ht'))
  exact speed_of_secant_product (by linarith only [d.large]) hy.1 hg
    (secant_product e d hb hm ht) (norm_nonneg _)

theorem secant_slope (e : Chord.Ends β D₀ L p z) (w : Window D₀ T L)
    (hb : β ≤ 1) (hm : D₀/L ≤ 1/128) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 0 < N) (hl : N ≤ L) (hw : 0 < arcSize N p z k) :
    |(arcSize N p z k / N)⁻¹*secantSlope p z k i r| ≤ 800/Real.sqrt N := by
  let t := segmentAt k i r
  have ht := segment_interior hi hr
  have ht' := Ioo_subset_Icc_self ht
  have hg : Chord.couplingAt p z t * Real.sqrt L ∈ Icc Real.pi (2*Real.pi) :=
    strength (c := 0) (e.pos) (clock_range hb (e.pos) (e.time_close ht'))
      (w.close _ (e.matrix_close ht'))
  have hh : 0 < GridLine.part k := inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))
  have hd : secantSlope p z k i r =
      deriv (Chord.couplingAt p z) t * GridLine.part k := by
    exact (((e.coupling_smooth w hb ht').1.differentiableAt le_rfl).hasDerivAt.comp r
      (segment_derivative k i r)).deriv
  rw [hd]
  have hw' : arcSize N p z k = GridLine.part k * Secant.weight N (clock z-clock p)
      (kinetic z-kinetic p) := by
    rw [arcSize,Secant.weight,Secant.weight,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    ring
  rw [hw'] at hw ⊢
  refine line_slope_rate hn hl ?_ hw hh ((by linarith only [Real.two_le_pi] :
    1 ≤ Real.pi).trans hg.1) (secant_gain e w hb hm ht).1
  unfold Secant.weight
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (clock z-clock p))]


end Gauge
end Critical.Shield.Method.Vary
