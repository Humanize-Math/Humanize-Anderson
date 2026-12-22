import Critical.MeterRatios
import Critical.TransitLevelVelocity
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMidSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem coupling_product (e : Ends β D₀ j w y) (d : Window D₀ T (scale j))
    (hb : β ≤ 1) (hm : D₀/scale j ≤ 1/128) (ht : t ∈ Ioo (0:ℝ) 1) :
    let b := couplingAt j w y
    |2*b t*deriv b t * time j w y t + (b t)^2 * firstChange j w y| ≤
      1152*‖secondChange w y‖ := by
  intro b
  let F (u : ℝ) := b u^2 * time j w y u
  have he (u) (hu : u ∈ Icc (0:ℝ) 1) :
      F u = 2*Real.pi^2 * root (matrix w y u) := by
    have hc : 0 < time j w y u :=
      lt_of_lt_of_le (by have := scale_pos j; positivity)
        (clock_range hb (scale_pos j) (e.time_close hu)).1
    have hs : 0 < root (matrix w y u) :=
      lt_trans (by norm_num) (d.close _ (e.matrix_close hu)).1
    unfold F b couplingAt
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hc.ne']
  have ht' := Ioo_subset_Icc_self ht
  have hg := ((e.coupling_smooth d hb ht').1.differentiableAt le_rfl).hasDerivAt
  have hx : HasDerivAt (time j w y) (firstChange j w y) t := by
    simpa only [one_mul,time,firstChange] using
      (((hasDerivAt_id' t).mul_const (firstChange j w y)).const_add (Record.Box.clock j w))
  have hd : HasDerivAt F (2*b t*deriv b t * time j w y t + (b t)^2 * firstChange j w y) t := by
    convert (hg.pow 2).mul hx using 1
    norm_num [b]
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)
  apply le_of_tendsto hs.abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
    with u hu hu'
  have hu₀ := Ioo_subset_Icc_self hu'
  let a := matrix w y t
  let c := matrix w y u
  have ha : ‖a‖ ≤ 1/128 := (e.matrix_close ht').trans hm
  have hc : ‖c‖ ≤ 1/128 := (e.matrix_close hu₀).trans hm
  have H := TwoLoop.Physical.root_lipschitz
    (cube (0,0,a) (show ‖a‖ ≤ 1/32 by linarith only [ha]))
    (show ‖c-a‖ ≤ 1/64 by linarith only [ha,hc,norm_sub_le c a])
    (Q := G (0,0,c)) (fun k l => by
      rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
      exact norm_le_pi_norm (c-a) _)
  have heq : ‖c-a‖ = |u-t| * ‖secondChange w y‖ := by
    rw [show c = matrix w y u from rfl,show a = matrix w y t from rfl,matrix,matrix,
      add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,secondChange]
  have hr : |root c - root a| ≤ 36*‖c-a‖ := H.2
  rw [heq] at hr
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (mem_Ioi.mp hu).ne')),
    he u hu₀,he t ht',← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi^2)]
  have hπ : 2*Real.pi^2 ≤ 32 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
  exact (mul_le_mul hπ hr (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
