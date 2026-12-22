import Critical.JointOffRaw

/-! Mask only the first endpoint of a smoothed test. The additional
oscillation is paid on a ball of volume O(u⁴), so the constant stays
bounded as the relative radius u/r tends to zero. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

abbrev Test := C(UnitTorus × UnitTorus,ℝ)

def removed (u : ℝ) (y : UnitTorus) (ψ : Test) : Test :=
  ⟨fun p => (1-cutoff u y p.1)*ψ p,by fun_prop⟩

theorem removed_point (u : ℝ) (y : UnitTorus) (ψ : Test) (p : UnitTorus × UnitTorus) :
    ‖removed u y ψ p‖ ≤ ‖ψ p‖ := by
  obtain ⟨ha,hb⟩ := cutoff_range u p.1 y
  rw [removed,ContinuousMap.coe_mk,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hb)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)

theorem removed_norm (u : ℝ) (y : UnitTorus) (ψ : Test) : ‖removed u y ψ‖ ≤ ‖ψ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p =>
    (removed_point u y ψ p).trans (ψ.norm_coe_le_norm p)

theorem removed_data {κ r M : ℝ} (hk : 0 < κ) (hr : 0 < r)
    (y : UnitTorus) (ψ : Test) (hf : ‖ψ‖ ≤ M/r^2) :
    Kernel.datum (removed (κ*r) y ψ) ≤ (8*κ)^4*M^2 := by
  let f : C(UnitTorus,ℝ) := ⟨fun x => ψ (x,x),by fun_prop⟩
  have hh : ‖f‖ ≤ M/r^2 := ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    fun x => ψ.norm_coe_le_norm (x,x)).trans hf
  have h := discarded hk hr y f hh
  rw [energy_eq] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [removed,ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    f,sub_mul,one_mul]

theorem cutoff_lip {u : ℝ} (hu : 0 < u) (y x x' : UnitTorus) :
    |cutoff u y x - cutoff u y x'| ≤ dist x x'/u := by
  have hn := div_nonneg (dist_nonneg (x := x) (y := x')) hu.le
  unfold cutoff
  simp only [ContinuousMap.coe_mk]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hu]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hu.le

private theorem factor_bound {a b U V E M : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : |b-a| ≤ E) (hv : |V| ≤ M) :
    |a*b*U - a^2*V| ≤ |U-V| + E*M := by
  rw [show a*b*U - a^2*V = (a*b)*(U-V) + a*(b-a)*V by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (mul_nonneg ha hb)]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ ha' hb hb')
  · rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) ha').trans he) hv (abs_nonneg _)
      ((abs_nonneg _).trans he)

def errorFn (ψ : Test) (z : Fin 3 → UnitTorus) (x : UnitTorus) :=
  |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|

theorem diameter (z : Fin 3 → UnitTorus) (j : Fin 3) :
    dist (z j) 0 ≤ uvVertexDiameter (Fin.cons 0 z) := by
  let w : Fin 4 → UnitTorus := Fin.cons 0 z
  change dist (w j.succ) (w 0) ≤ uvVertexDiameter w
  unfold uvVertexDiameter
  exact Finset.le_sup' (fun p : Fin 4 × Fin 4 => dist (w p.1) (w p.2))
    (Finset.mem_univ (j.succ,0))

theorem error_point {u : ℝ} (hu : 0 < u) (y : UnitTorus) (ψ : Test)
    (z : Fin 3 → UnitTorus) (x : UnitTorus) :
    errorFn (removed u y ψ) z x ≤ errorFn ψ z x +
      (Metric.ball y (4*u)).indicator (fun _ =>
        uvVertexDiameter (Fin.cons 0 z)/u * ‖ψ‖^2) x := by
  by_cases hx : x ∈ Metric.ball y (4*u)
  · rw [Set.indicator_of_mem hx]
    obtain ⟨ha,ha'⟩ := cutoff_range u x y
    obtain ⟨hb,hb'⟩ := cutoff_range u (x+z 1) y
    have hh : |(1-cutoff u y (x+z 1)) - (1-cutoff u y x)| ≤
        uvVertexDiameter (Fin.cons 0 z)/u := by
      rw [sub_sub_sub_cancel_left]
      apply (cutoff_lip hu _ _ _).trans
      rw [dist_comm,show dist (x+z 1) x = dist (z 1) 0 by simp]
      exact div_le_div_of_nonneg_right (diameter z 1) hu.le
    have hv : |ψ (x,x)^2| ≤ ‖ψ‖^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (ψ.norm_coe_le_norm _) _
    simp only [errorFn,anchoredCoarseCovarianceTest,mem_univ,and_self,if_true,
      removed,ContinuousMap.coe_mk,mul_pow]
    rw [mul_mul_mul_comm]
    exact factor_bound (sub_nonneg.mpr ha') (sub_le_self _ ha)
      (sub_nonneg.mpr hb') (sub_le_self _ hb) hh hv
  · have hh : cutoff u y x = 1 := cutoff_one hu (le_of_not_gt hx)
    rw [Set.indicator_of_not_mem hx,add_zero]
    simp only [errorFn,anchoredCoarseCovarianceTest,mem_univ,and_self,if_true,
      removed,ContinuousMap.coe_mk,hh,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),abs_zero]
    exact abs_nonneg _



theorem error_integrable (ψ : Test) (z : Fin 3 → UnitTorus) : Integrable (errorFn ψ z) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  unfold errorFn
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true]
  fun_prop

theorem error_integral {r κ B : ℝ} (hr : 0 < r) (hk : 0 < κ) (hk' : κ ≤ 1) (y : UnitTorus)
    (ψ : Test) (z : Fin 3 → UnitTorus) (hp : ‖ψ‖ ≤ B/r^2)
    (he : (∫ x, errorFn ψ z x) ≤ (B/r)*uvVertexDiameter (Fin.cons 0 z)) :
    (∫ x, errorFn (removed (κ*r) y ψ) z x) ≤
      ((B+8^4*B^2)/r)*uvVertexDiameter (Fin.cons 0 z) := by
  let u := κ*r
  have hu := mul_pos hk hr
  let D := uvVertexDiameter (Fin.cons (α := fun _ => UnitTorus) 0 z)
  have hd : 0 ≤ D := uvVertexDiameter_nonneg _
  let M := D/u*‖ψ‖^2
  have hm : 0 ≤ M := mul_nonneg (div_nonneg hd hu.le) (sq_nonneg _)
  let A := Metric.ball y (4*u)
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hi := (integrable_const (μ := (volume : Measure UnitTorus)) M).indicator hA
  have h₀ := integral_mono (error_integrable _ _) ((error_integrable ψ z).add hi)
    (error_point hu y ψ z)
  simp only [Pi.add_apply] at h₀
  rw [integral_add (error_integrable ψ z) hi,integral_indicator_const _ hA,smul_eq_mul] at h₀
  refine h₀.trans ((add_le_add he
    (mul_le_mul_of_nonneg_right (ball_upper y (show 0 < 4*u by unfold u; positivity)) hm)).trans ?_)
  have h₁ : M ≤ D/u*(B/r^2)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (div_nonneg hd hu.le)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans ?_
  have h₂ : (2*(4*u))^4*(D/u*(B/r^2)^2) = κ^3*(8^4*B^2/r*D) := by
    unfold u
    field_simp
    ring
  rw [h₂,add_div,add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hk.le hk'))

end Critical.Shield.Alarm.OffBall

