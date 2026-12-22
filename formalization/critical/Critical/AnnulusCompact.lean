import Critical.AnnulusCriterion

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCompactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}



/-- On the right of a compact Green operator, bounded strong convergence
becomes convergence in norm, by testing a finite net of its image. -/
theorem compact_test {ι : Type*} {l : Filter ι} {T : ι → Operator} {D : Operator}
    (hc : IsCompactOperator D) (hK : 0 < K) (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (ht : ∀ x, Tendsto (fun i => T i x) l (𝓝 0)) :
    Tendsto (fun i => T i * D) l (𝓝 0) := by
  obtain ⟨S,hs,hh⟩ := hc.image_closedBall_subset_compact 1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨F,_,hf,hu⟩ := hs.finite_cover_balls
    (by positivity : 0 < (ε/4)/K)
  have he : ∀ᶠ i in l, ∀ x ∈ F, dist (T i x) 0 < ε/4 :=
    (eventually_all_finite hf).mpr fun x _ => Metric.tendsto_nhds.mp (ht x) _ (by positivity)
  filter_upwards [hb,he] with i hi h
  rw [dist_zero_right,← show ‖(T i * D).restrictScalars ℝ‖ = ‖T i * D‖ from (T i * D).norm_restrictScalars]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε/2)
    (fun x hx => ?_)) (half_lt_self hε)
  have hz : D x ∈ S := hh (Set.mem_image_of_mem _ (by simp [Metric.mem_closedBall,hx]))
  obtain ⟨z,hz'⟩ := Set.mem_iUnion.mp (hu hz)
  obtain ⟨hz'',hsmall⟩ := Set.mem_iUnion.mp hz'
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hK] at hsmall
  have hc' := h z hz''
  rw [dist_zero_right] at hc'
  change ‖T i (D x)‖ ≤ ε/2
  rw [← sub_add_cancel (D x) z,map_add]
  refine (norm_add_le _ _).trans (add_le_add
    (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) hc'.le
    |>.trans ?_)
  linarith only [hsmall]



theorem compact_derivative {V : ℝ → Operator} {D T : Operator} {t : ℝ}
    (hc : IsCompactOperator D) (hK : 0 ≤ K)
    (hb : ∀ᶠ u in 𝓝[≠] t, ‖V u - V t‖ ≤ K * ‖u-t‖)
    (hd : ∀ x, HasDerivAt (fun u => V u x) (T x) t) :
    HasDerivAt (fun u => V u * D) (T * D) t := by
  let W := fun u => slope V t u - T
  have hh : ∀ᶠ u in 𝓝[≠] t, ‖W u‖ ≤ K + ‖T‖ + 1 := by
    filter_upwards [hb,self_mem_nhdsWithin] with u hu ne
    have hu' : 0 < ‖u-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have h₀ : ‖slope V t u‖ ≤ K := by
      rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ hu',mul_comm]
      exact hu
    exact (norm_sub_le _ _).trans (by linarith only [h₀])
  have ht (x) : Tendsto (fun u => W u x) (𝓝[≠] t) (𝓝 0) := by
    have hu := (hasDerivAt_iff_tendsto_slope.mp (hd x)).sub
      (tendsto_const_nhds (x:=T x))
    rw [sub_self] at hu
    simpa only [W,slope_fun_def,vsub_eq_sub,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply] using hu
  have h := compact_test hc (by positivity) hh ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  have he := h.add (tendsto_const_nhds (x:=T*D))
  rw [zero_add] at he
  refine he.congr' (.of_forall fun u => ?_)
  dsimp only [W]
  rw [sub_mul,sub_add_cancel,slope_def_module,slope_def_module,smul_mul_assoc,sub_mul]

end Critical.Shield.Method.Vary.Lens.Annular
