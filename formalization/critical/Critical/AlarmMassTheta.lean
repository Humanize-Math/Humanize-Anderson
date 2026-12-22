import Critical.AlarmMassSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Continuum limit of the isotropic massive heat trace, with
the normalization of the unit torus fixed by Poisson summation. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

def theta (a : ℝ) := ∑' j : ℤ, Real.exp (-Real.pi * a * (j:ℝ)^2)

theorem theta_sum {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => Real.exp (-Real.pi * a * (j:ℝ)^2)) := by
  have hh : Summable (fun n : ℕ => Real.exp (-Real.pi * a * (n:ℝ)^2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
      (summable_geometric_of_lt_one (Real.exp_pos (-Real.pi*a)).le
        (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))))
    intro n
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (n:ℝ),neg_mul,neg_mul,neg_mul,
      neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n) (by positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_natCast,Int.cast_neg,neg_sq]
  exact ⟨hh,hh⟩

theorem theta_infty : Tendsto theta atTop (𝓝 1) := by
  let f := fun (a : ℝ) (j : ℤ) => Real.exp (-Real.pi * a * (j:ℝ)^2)
  let g := fun j : ℤ => if j = 0 then (1:ℝ) else 0
  have ht (j : ℤ) : Tendsto (fun a => f a j) atTop (𝓝 (g j)) := by
    by_cases hj : j = 0
    · simp [hj,f,g]
    have h₀ : 0 < Real.pi*(j:ℝ)^2 := by positivity
    simp only [g,if_neg hj]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop h₀)).congr (fun a => ?_)
    change Real.exp (-(Real.pi*(j:ℝ)^2*a)) = Real.exp _
    congr 1
    ring
  have hu : ∀ᶠ a : ℝ in atTop, ∀ j, ‖f a j‖ ≤ f 1 j := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
    intro j
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _))
  have hs : (∑' j, g j) = 1 := by simp [g]
  exact hs ▸ tendsto_tsum_of_dominated_convergence (theta_sum zero_lt_one) ht hu

theorem heat_sum {t : ℝ} (ht : 0 < t) (m : ℝ) :
    Summable (fun k : Grid 4 => freeHeatSymbol t (massiveFrequency m k)) := by
  refine ((heatConnectorWeight_summable (m := m) ht).mul_left ((2*t)⁻¹)).congr ?_
  intro k
  rw [heatConnectorWeight,inv_mul_cancel_left₀ (by positivity)]

def scalarTrace (t : ℝ) :=
  ∑' k : Grid 4, freeHeatSymbol t (massiveFrequency 1 k)

theorem scalarTrace_eq {t : ℝ} (ht : 0 < t) :
    scalarTrace t = Real.exp (-t)*(theta (4*Real.pi*t))^4 := by
  classical
  have hbox : Tendsto (fun s : Finset ℤ => Fintype.piFinset
      (fun _ : Fin 4 => s)) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (u.biUnion fun k => univ.image k)] with s hs
    intro k hk
    exact Fintype.mem_piFinset.mpr fun i => hs
      (mem_biUnion.mpr ⟨k,hk,mem_image_of_mem k (mem_univ i)⟩)
  have he := ((heat_sum ht 1).hasSum.comp hbox)
  have hv := (((theta_sum (show 0 < 4*Real.pi*t by positivity)).hasSum.pow 4).const_mul
    (Real.exp (-t)))
  refine tendsto_nhds_unique he (hv.congr fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [sum_pow',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Real.exp_sum,← Real.exp_add,freeHeatSymbol,massiveFrequency,
    periodicFrequency,squareSum,mul_add,mul_one,Finset.mul_sum]
  simp only [gridPoint,div_one]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

theorem scalar_limit :
    Tendsto (fun t => t^2 * scalarTrace t) (𝓝[>] (0:ℝ)) (𝓝 (1/(16*Real.pi^2))) := by
  have hu : Tendsto (fun t : ℝ => (4*Real.pi*t)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).const_mul (4*Real.pi)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by positivity : 0 < 4*Real.pi) ht
  have hh : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_id.neg.rexp).continuousWithinAt
      (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
  have hl := (hh.mul ((theta_infty.comp hu).pow 4)).div_const (16*Real.pi^2)
  rw [one_pow,mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := Real.pi_pos
  have ht' : 0 < 4*Real.pi*t := by positivity
  change Real.exp (-t) * theta ((4*Real.pi*t)⁻¹)^4 / (16*Real.pi^2) = _
  rw [scalarTrace_eq ht]
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ht',
    ← Real.sqrt_eq_rpow,show -Real.pi / (4*Real.pi*t) = -Real.pi * (4*Real.pi*t)⁻¹ from
      div_eq_mul_inv _ _,mul_pow,div_pow,show Real.sqrt (4*Real.pi*t)^4 = (4*Real.pi*t)^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht'.le]]
  field_simp
  ring

end Critical.Shield.Alarm.Mass
