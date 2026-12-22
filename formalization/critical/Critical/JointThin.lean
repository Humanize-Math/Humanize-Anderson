import Critical.JointScore
import Critical.JointHeatFourth

/-! Local mass on a sparse active set. Only the full comparison
solution needs a spatial fourth moment. The error of the compressed
solution is paid in the Hilbert norm before taking the restriction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 92000

variable (F G : ℕ → C(UnitTorus,ℝ)) (l : ℕ)
  {β N n L B τ : ℝ} {s : Setup β}

private theorem young {A : ℝ} (ha : 0 < A) (f g : ℂ) :
    ‖f‖^2 ≤ 2*‖f-g‖^2 + A*‖g‖^4 + A⁻¹ := by
  have h₀ : ‖f‖ ≤ ‖f-g‖+‖g‖ := by simpa only [sub_add_cancel] using norm_add_le (f-g) g
  have h₁ : 2*‖g‖^2 ≤ A*‖g‖^4 + A⁻¹ := by
    rw [← one_div,add_div' _ _ _ ha.ne',le_div_iff₀ ha]
    linarith only [sq_nonneg (A*‖g‖^2-1)]
  linarith only [h₁,pow_le_pow_left₀ (norm_nonneg _) h₀ 2,sq_nonneg (‖f-g‖-‖g‖)]

theorem charge_local {E : Set UnitTorus} (he : MeasurableSet E)
    {u w : UnitTorusL2}
    (hu : ∀ᵐ z ∂(volume : Measure UnitTorus), u z ≠ 0 → z ∈ E)
    (hw : Integrable (fun z => ‖w z‖^4) (volume : Measure UnitTorus))
    {A : ℝ} (ha : 0 < A) :
    charge F G l u ≤ 2*‖u-w‖^2 + A*fourth w + A⁻¹*volume.real (activeUnion F G l ∩ E) := by
  have hi := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hj := (Lp.memLp (u-w)).integrable_norm_pow (p := 2) (by decide)
  have hE := (measurable_union F G l).inter he
  let g := (activeUnion F G l ∩ E).indicator (fun _ => A⁻¹)
  have hg : Integrable g volume := (integrable_const _).indicator hE
  refine (integral_mono_ae (hi.indicator (measurable_union F G l))
    (((hj.const_mul 2).add (hw.const_mul A)).add hg) ?_).trans_eq ?_
  · filter_upwards [hu,Lp.coeFn_sub u w] with z hz hzw
    simp only [Pi.add_apply, hzw, Pi.sub_apply]
    have h₀ : 0 ≤ g z := Set.indicator_nonneg (fun _ _ => by positivity) z
    by_cases h : z ∈ activeUnion F G l
    · rw [Set.indicator_of_mem h]
      by_cases h' : u z = 0
      · rw [h',norm_zero,zero_pow (by decide : 2 ≠ 0)]
        positivity
      rw [show g z = A⁻¹ from Set.indicator_of_mem (show z ∈ activeUnion F G l ∩ E from ⟨h,hz h'⟩) _]
      exact young ha _ _
    rw [Set.indicator_of_not_mem h]
    positivity
  rw [integral_add' ((hj.const_mul _).add (hw.const_mul _)) hg,
    integral_add' (hj.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_const_mul,complexL2_integral_norm_sq]
  unfold g
  rw [integral_indicator_const _ hE,smul_eq_mul,mul_comm _ (A⁻¹)]
  rfl

def patch (n C t : ℝ) (y : UnitTorus) :=
  testing ((C*n+1)*Real.sqrt t) y

theorem charge_smooth (i : Cutoff) (r : Mesh s N (micro L B i)) (hn : 0 < n)
    {k : ℕ} (hk : k < r.k) (hl : l < k) {C T P E : ℝ} (hp : 0 < P) (he : 0 < E)
    {u w : UnitTorusL2} {y : UnitTorus}
    (hu : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ testing (C*n*Real.sqrt (r.t (k+1))) y → u z = 0)
    (hw : Integrable (fun z => ‖w z‖^4) (volume : Measure UnitTorus))
    (hw' : fourth w ≤ P*T^2) (hc : ‖u-w‖^2 ≤ E/4*T^2)
    (hE : volume.real (activeUnion F G l ∩ patch n C (r.t (k+1)) y) ≤ E^2/(16*P)*T^2) :
    charge F G l (smoothAt r hn l u) ≤ E*T^2 := by
  have ht := r.pos (l+1)
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hf := Screen.CutHeat.fourth_contraction hσ (χ_measurable (r.t (l+1)))
    (χ_range (r.t (l+1))) w hw
  let U := smoothAt r hn l
  have h₁ : ∀ᵐ z ∂(volume : Measure UnitTorus),
      U u z ≠ 0 → z ∈ patch n C (r.t (k+1)) y := by
    filter_upwards [smooth_support r hn l hu] with z hz
    intro h
    have hr := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hk)
    exact Metric.mem_closedBall.mpr (by linarith only [hz h,hr,Real.sqrt_nonneg (r.t (k+1))])
  have h₂ : ‖U u-U w‖^2 ≤ E/4*T^2 := by
    rw [← map_sub]
    apply le_trans _ hc
    exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (smoothAt_contract i r hn l))) _
  have h₃ : 0 < E/(4*P) := by positivity
  refine (charge_local F G l (E := patch n C (r.t (k+1)) y)
    measurableSet_closedBall h₁ hf.1 h₃).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hf.2.trans hw') h₃.le))
    (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr h₃.le))).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Method

