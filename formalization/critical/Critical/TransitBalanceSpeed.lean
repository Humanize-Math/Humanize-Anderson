import Critical.TransitBalance

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Seed Method Readout Mass
open scoped FixedMass Topology
local instance transitBalanceSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000


/-- Weighted convergence at the cutoff length. -/
structure Fades (u : ℕ → ℝ) (ρ : ℝ) (e : ℕ → ℝ) : Prop where
  plain : Tendsto e atTop (𝓝 0)
  weighted : Tendsto (fun n => (u n)^ρ * e n) atTop (𝓝 0)

namespace Fades
variable {u f g : ℕ → ℝ} {a ρ : ℝ}

theorem scale (h : Fades u ρ f) (C : ℝ) : Fades u ρ (fun n => C*f n) := by
  constructor
  · simpa only [mul_zero] using h.plain.const_mul C
  have hh := h.weighted.const_mul C
  rw [mul_zero] at hh
  exact hh.congr fun n => mul_left_comm _ _ _

theorem mul_right (h : Fades u ρ f) (C : ℝ) : Fades u ρ (fun n => f n*C) := by
  simpa only [mul_comm C] using h.scale C

theorem plus (h : Fades u ρ f) (k : Fades u ρ g) : Fades u ρ (fun n => f n+g n) := by
  constructor
  · simpa only [add_zero] using h.plain.add k.plain
  simpa only [add_zero,mul_add] using h.weighted.add k.weighted

theorem join (h : Fades u ρ f) (k : Fades u ρ g) (hu : Tendsto u atTop atTop) :
    Fades u ρ (fun n => max (f n) (g n)) := by
  constructor
  · simpa only [max_self] using h.plain.max k.plain
  have hh := h.weighted.max k.weighted
  rw [max_self] at hh
  refine hh.congr' ?_
  filter_upwards [hu.eventually_ge_atTop 0] with n hn
  exact (mul_max_of_nonneg _ _ (Real.rpow_nonneg hn ρ)).symm

theorem negative (hu : Tendsto u atTop atTop) (ha : 0 < a) (hr : ρ < a) :
    Fades u ρ (fun n => (u n)^(-a)) := by
  constructor
  · exact (tendsto_rpow_neg_atTop ha).comp hu
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp hu).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,← Real.rpow_add hn]
  congr 1
  ring

theorem power (hu : Tendsto u atTop atTop) (ha : 0 < a) (hr : ρ < a) (A : ℝ) :
    Fades u ρ (fun n => A/(u n)^a) := by
  have hh := (negative hu ha hr).scale A
  constructor
  · refine hh.plain.congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0] with n hn
    rw [Real.rpow_neg hn.le,div_eq_mul_inv]
  refine hh.weighted.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with n hn
  rw [Real.rpow_neg hn.le,div_eq_mul_inv]

theorem inv (hu : Tendsto u atTop atTop) (hr : ρ < 1) (A : ℝ) :
    Fades u ρ (fun n => A/u n) := by
  simpa only [Real.rpow_one] using power hu zero_lt_one hr A

theorem sqrt (hu : Tendsto u atTop atTop) (hr : ρ < 1/2) (A : ℝ) :
    Fades u ρ (fun n => A/Real.sqrt (u n)) := by
  simpa only [Real.sqrt_eq_rpow] using power hu (by norm_num : (0:ℝ) < 1/2) hr A

theorem massRate (hu : Tendsto u atTop atTop) (hr : ρ < 1/2) (A : ℝ) (p : ℕ) :
    Fades u ρ (fun n => Mass.rate A p (u n)) := by
  refine ⟨(Mass.rate_zero A p).comp hu,?_⟩
  have he := ((isLittleO_log_rpow_rpow_atTop (p:ℝ)
    (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp hu).const_mul A
  simp only [mul_zero,Real.rpow_natCast,Function.comp_def] at he
  refine he.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with n hn
  rw [Mass.rate,Real.rpow_sub hn,div_div_eq_mul_div]
  ring

theorem fourth (hu : Tendsto u atTop atTop) (hr : ρ < 1/4) (A : ℝ) :
    Fades u ρ (fun n => A/fourthRoot (u n)) := by
  have he (n) (hn : 0 < u n) : fourthRoot (u n) = (u n)^(1/4:ℝ) := by
    rw [fourthRoot,Real.rpow_def_of_pos hn]
    congr 1
    ring
  have hh := power hu (by norm_num : (0:ℝ) < 1/4) hr A
  constructor
  · refine hh.plain.congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0] with n hn
    rw [he n hn]
  refine hh.weighted.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with n hn
  rw [he n hn]

theorem eighth (hu : Tendsto u atTop atTop) (hr : ρ < 1/8) :
    Fades u ρ (fun n => Force.small (u n)) := by
  refine ⟨Force.small_tendsto.comp hu,?_⟩
  refine (negative hu (by norm_num : (0:ℝ) < 1/8) hr).weighted.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with n hn
  rw [Force.small,fourthRoot,Real.sqrt_eq_rpow,← Real.exp_mul,Real.rpow_neg hn.le,
    Real.rpow_def_of_pos hn (1/8:ℝ),
    show Real.log (u n) / 4 * (1 / 2) = Real.log (u n) * (1 / 8) by ring]

theorem tiny (hu : Tendsto u atTop atTop) (hr : ρ < 1/512) :
    Fades u ρ (fun n => Force.tiny (u n)) := by
  simpa only [Force.tiny,neg_div] using negative hu (by norm_num : (0:ℝ) < 1/512) hr

end Fades
end Critical.Shield.Alarm

