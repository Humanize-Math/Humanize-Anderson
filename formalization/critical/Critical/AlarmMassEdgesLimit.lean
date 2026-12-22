import Critical.AlarmMassEdges
import Critical.AlarmMassSmooth

/-! Continuum values of both diagrams hold along arbitrary
shrinking radii with the reference matrix tending to identity. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Real
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem edge_dom (a : RealAxis.HeatSymbol) (x : ℝ) :
    ContinuousOn (edgeFunction a x) (Ioc 1 2) ∧
    ∀ u ∈ Ioc (1:ℝ) 2, ‖edgeFunction a x u‖ ≤ 2*normalized a (radiusTime x) := by
  let t := radiusTime x
  have ht : 0 < t := pos x
  have hh (k : Grid 4) (u : ℝ) (hu : u ∈ Ioc (1:ℝ) 2) :
      freeHeatSymbol (u*t) (a.ω k) ≤ freeHeatSymbol t (a.ω k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_mul_of_one_le_left ht.le hu.1.le)) (a.pos k).le)
  constructor
  · refine continuousOn_const.mul (continuousOn_tsum
      (f := fun k (u : ℝ) => freeHeatSymbol (u*t) (a.ω k))
      (fun _ => by unfold freeHeatSymbol; fun_prop) (heat_summable ht a) ?_)
    intro k u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ freeHeatSymbol (u*t) (a.ω k) from (Real.exp_pos _).le)]
    exact hh k u hu
  · intro u hu
    unfold edgeFunction normalized heatTrace
    have hp := mul_pos (zero_lt_one.trans hu.1) ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun k => ((Real.exp_pos _).le : 0 ≤ freeHeatSymbol (u*t) (a.ω k))) :
      0 ≤ 2*t^2 * ∑' k, freeHeatSymbol (u*t) (a.ω k)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k => hh k u hu)
      (heat_summable hp a) (heat_summable ht a)) (by positivity)

theorem continuum_integral :
    (∫ u in Ioc (1:ℝ) 2, 2*continuum * u^(-2:ℤ)) = continuum := by
  have he : (0:ℝ) ∉ Set.uIcc (1:ℝ) 2 := by norm_num [Set.uIcc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,he⟩)]
  norm_num
  ring

variable {a : ℕ → RealAxis.HeatSymbol} {G : ℕ → KineticMatrix} {x : ℕ → ℝ}

theorem moving_trace (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (a n).ω = matrixSymbol (G n))
    (hx : Tendsto (fun n => radiusTime (x n)) atTop (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => normalized (a n) (u*radiusTime (x n))) atTop (𝓝 continuum) := by
  have ht := hx.const_mul u
  rw [mul_zero] at ht
  exact heat_limit (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun _ => mul_pos hu (pos _)⟩)
    (deviation_limit hG) (ha.mono fun n h => deviation_bound _ _ h)

theorem edge_limit (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (a n).ω = matrixSymbol (G n))
    (hx : Tendsto (fun n => radiusTime (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => edge (a n) (x n)) atTop (𝓝 continuum) := by
  have hh := moving_trace hG ha hx zero_lt_one
  simp only [one_mul] at hh
  obtain ⟨K,hK⟩ := hh.bddAbove_range
  simp_rw [edge_integral]
  rw [← continuum_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2*K)
    (fun n => (edge_dom (a n) (x n)).1.aestronglyMeasurable measurableSet_Ioc)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((edge_dom _ _).2 u hu).trans
      (mul_le_mul_of_nonneg_left (hK ⟨n,rfl⟩) zero_le_two)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hp := zero_lt_one.trans hu.1
    refine (((moving_trace hG ha hx hp).const_mul 2).mul_const (u^(-2:ℤ))).congr ?_
    intro n
    unfold edgeFunction normalized
    rw [zpow_neg,zpow_ofNat,mul_pow]
    field_simp
    ring

theorem zero_limit (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (a n).ω = matrixSymbol (G n))
    (hx : Tendsto (fun n => radiusTime (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => edge₀ (a n) (x n)) atTop (𝓝 (2*continuum)) := by
  have hh := moving_trace hG ha hx zero_lt_one
  simp only [one_mul] at hh
  have hl := (hx.neg.mul_const (1+2*frequency 0)).rexp
  rw [neg_zero,zero_mul,Real.exp_zero] at hl
  have hu : Tendsto (fun n => link (a n) (x n) 0/radiusTime (x n))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => ?_) (fun n => (link_bounds _ _ _).2)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      ((a n).upper 0) (neg_nonpos.mpr (pos (x n)).le))).trans (link_bounds _ _ _).1
  simp_rw [zero_integral]
  simpa only [mul_one] using ((hh.const_mul 2).mul hu)

def edgeError (a : RealAxis.HeatSymbol) (x A : ℝ) :=
  8*|edge a x - loop A| + 4*|edge₀ a x - 2*loop A|

theorem edge_error_limit (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (a n).ω = matrixSymbol (G n))
    (hx : Tendsto (fun n => radiusTime (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => edgeError (a n) (x n) (coefficient (G n))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hl : Tendsto (fun n => loop (coefficient (G n))) atTop (𝓝 continuum) := by
    have hu := (hc.const_mul 8).inv₀ (by positivity)
    simpa only [loop,continuum,one_div,show 8*(2*Real.pi^2) = 16*Real.pi^2 by ring] using hu
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using
    ((((edge_limit hG ha hx).sub hl).abs.const_mul 8).add
      (((zero_limit hG ha hx).sub (hl.const_mul 2)).abs.const_mul 4))

end Critical.Shield.Alarm.Mass
