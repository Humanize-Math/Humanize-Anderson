import Critical.LoopResponse
import Critical.LoopReciprocal

/-! The two branches of the time weight, the single-mode heat integral,
and its logarithmic normalization. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set
set_option maxHeartbeats 410000
variable {T t : ℝ}

def cap (T t : ℝ) :=
  if t ≤ T then (1:ℝ) else if t ≤ 2*T then 2*T/t-1 else 0

theorem cap_measurable (T : ℝ) : Measurable (cap T) := by
  unfold cap
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iic
    ((measurable_const.div measurable_id).sub measurable_const) measurable_const

theorem cap_one (h : t ≤ T) : cap T t = 1 := if_pos h

theorem cap_zero (ht : 0 < T) (h : 2*T < t) : cap T t = 0 := by
  rw [cap,if_neg (by linarith only [ht,h]),if_neg (not_le.mpr h)]

theorem cap_tilt (h : t ∈ Ioc T (2*T)) : cap T t = tilt T t := by
  rw [cap,if_neg (not_le.mpr h.1),if_pos h.2,tilt]

theorem cap_range (ht : 0 < T) (_hu : 0 < t) : 0 ≤ cap T t ∧ cap T t ≤ 1 := by
  rcases le_or_gt t T with h|h
  · rw [cap_one h]
    exact ⟨zero_le_one,le_rfl⟩
  rcases le_or_gt t (2*T) with h'|h'
  · rw [cap_tilt ⟨h,h'⟩]
    exact tilt_bounds ht ⟨h.le,h'⟩
  rw [cap_zero ht h']
  exact ⟨le_rfl,zero_le_one⟩

theorem cap_split {b : ℝ} (ht : 0 < T) (hb : b ≤ T)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume b T)
    (hg : IntervalIntegrable (fun t => f t * tilt T t) volume T (2*T)) :
    (∫ t in Ioc b (2*T), f t * cap T t) =
      (∫ t in b..T, f t) + ∫ t in T..2*T, f t * tilt T t := by
  have hu : T ≤ 2*T := by linarith
  have h₁ : EqOn (fun t => f t * cap T t) f (Ioc b T) := by
    intro t ht
    exact (congrArg (f t * ·) (cap_one ht.2)).trans (mul_one _)
  have h₂ : EqOn (fun t => f t * cap T t) (fun t => f t * tilt T t) (Ioc T (2*T)) :=
    fun t h => congrArg (f t * ·) (cap_tilt h)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at hg
  rw [← Ioc_union_Ioc_eq_Ioc hb hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.congr_fun h₁.symm measurableSet_Ioc) (hg.congr_fun h₂.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
    intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hu]

theorem cap_integral {T a : ℝ} (ht : 0 < T) (ha : 0 < a) :
    (∫ t in Ioc 0 (2*T), (t * cap T t) * Real.exp (-t*a)) = (1-Real.exp (-T*a))^2 / a^2 := by
  let f (t : ℝ) := t * Real.exp (-a*t)
  have he (t : ℝ) : (t * cap T t) * Real.exp (-t*a) = f t * cap T t := by
    unfold f
    rw [show -t*a = -a*t by ring]
    ring
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨hl,hr⟩ := subinterval ht (hf.intervalIntegrable 0 (2*T))
  simp_rw [he]
  rw [cap_split ht ht.le hl hr]
  change triangle (fun t => t * Real.exp (-a*t)) T = _
  rw [heat_triangle ha ht,response,div_pow,show -a*T = -T*a by ring]

theorem cap_log {T : ℝ} (ht : 1 ≤ T) :
    (∫ t in Ioc 1 (2*T), cap T t * t⁻¹) = Real.log T + (1 - Real.log 2) := by
  have hh := zero_lt_one.trans_le ht
  have h₁ := (reciprocal zero_lt_one ht).1
  have h₂ := (reciprocal hh (show T ≤ 2*T by linarith)).1.mul_continuousOn (tilt_cont hh)
  simp_rw [mul_comm (cap T _)]
  rw [cap_split hh ht h₁ h₂,tilt_integral hh,integral_inv_of_pos zero_lt_one hh,div_one]

end Critical.TwoLoop.Return.FinitePart
end

