import Critical.ScoreRecovery

/-! The squared norm is independent of the moving observation center.
Bound a dual pairing by the compact quadratic observation at an
arbitrary short time, then let that time tend to zero. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

private theorem dual (a : RealAxis.HeatSymbol) {s : ℝ} (hs : 0 < s) (u : UnitTorusL2)
    (hu : ‖u‖ = 1) (q : UnitTorusDomain) :
    2*(⟪(q:UnitTorusL2),u⟫_ℂ).re - ‖(q:UnitTorusL2)‖^2 ≤
      s*(⟪Screen.corr a s u,u⟫_ℂ).re + 4*s*‖bareDomainOperator 1 q‖ := by
  let T := Screen.corr a s
  let f := (q:UnitTorusL2)
  have he : T.toLinearMap.IsSymmetric :=
    (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
      (fun z => Complex.conj_eq_iff_im.mpr (Screen.corr_real a s z))
  have hz : (⟪T u,f⟫_ℂ).re = (⟪T f,u⟫_ℂ).re := by
    have hh : ⟪T u,f⟫_ℂ = ⟪u,T f⟫_ℂ := he _ _
    rw [hh,←inner_conj_symm,Complex.conj_re]
  have hh : 0 ≤ (⟪T (u-f),u-f⟫_ℂ).re := Screen.corr_pos a hs _
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hz] at hh
  have hc : s*(⟪T f,f⟫_ℂ).re ≤ ‖f‖^2 := by
    refine (mul_le_mul_of_nonneg_left (((Complex.re_le_norm _).trans
      (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right
        (T.le_of_opNorm_le (TestingScale.corr_size a hs) _) (norm_nonneg _))) hs.le).trans_eq ?_
    field_simp
    exact (sq _).symm
  have hi := ((Complex.re_le_norm ⟪f-(s:ℂ) • T f,u⟫_ℂ).trans (norm_inner_le_norm _ _))
  rw [inner_sub_left,Complex.sub_re,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    norm_sub_rev,hu,mul_one] at hi
  change 2*(⟪f,u⟫_ℂ).re - ‖f‖^2 ≤ s*(⟪T u,u⟫_ℂ).re + _
  linarith only [hi.trans (corrected a hs q),hc,mul_nonneg hs.le hh]

variable {b : ℕ → Window} {δ : ℝ} {e : EuclideanRealL2} {p : ∀ n, Ray (b n) δ}

theorem dual_at (h : Rays p e) (k : RareWeakPDETest) {σ : ℝ} (hs : 0 < σ) :
    2*⟪k.asLp,e⟫_ℝ - ‖k.asLp‖^2 ≤
      σ*⟪e,rareEuclideanCorrection hs e⟫_ℝ + 4*σ*TestingScale.energy k := by
  have ht := h.corr (fun n => mul_pos hs (b n).pos) hs
    (tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_right₀ _ (b n).pos.ne').symm))
  refine le_of_tendsto_of_tendsto
    (((h.weak k.asLp).const_mul 2).sub_const (‖k.asLp‖^2))
    ((ht.const_mul σ).add_const _) ?_
  filter_upwards [(Direct.cleanScale h.period).ready k] with n hn
  obtain ⟨q,hq,_,_,he⟩ := hn
  have hh := dual (b n).a (mul_pos hs (b n).pos) _ (p n).low.unit q
  rw [hq,Window.lift_pair] at hh
  refine le_trans (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _)
      ((b n).lift_norm k.asLp) 2) _) (hh.trans ?_)
  rw [mul_assoc σ (b n).t,←mul_assoc (4:ℝ) σ (b n).t,mul_assoc (4*σ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

theorem dual_norm (e : EuclideanRealL2) {σ : ℝ} (hs : 0 < σ) :
    σ*⟪e,rareEuclideanCorrection hs e⟫_ℝ ≤ ‖e‖^2 := by
  refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm e _).trans
    (mul_le_mul_of_nonneg_left ((rareEuclideanCorrection hs).le_of_opNorm_le
      (rareEuclideanCorrection_norm_le hs) _) (norm_nonneg e))) hs.le).trans_eq ?_
  field_simp
  exact (sq _).symm

theorem norm_le_of_form (h : Rays p e) {C : ℝ}
    (hu : ∀ s : ℝ, ∀ hs : 0 < s, s*⟪e,rareEuclideanCorrection hs e⟫_ℝ ≤ C) :
    ‖e‖^2 ≤ C := by
  have ht : ∀ k : RareWeakPDETest, 2*⟪k.asLp,e⟫_ℝ - ‖k.asLp‖^2 ≤ C := by
    intro k
    have hp : Tendsto (fun s : ℝ => C+4*s*TestingScale.energy k) (𝓝[>] 0) (𝓝 C) := by
      simpa only [mul_zero,zero_mul,add_zero] using
        (((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)) :
          Continuous (fun s : ℝ => C+4*s*TestingScale.energy k)).continuousWithinAt
          (s := Ioi 0) (x := 0)).tendsto
    refine ge_of_tendsto hp ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (dual_at h k hs).trans (add_le_add (hu s hs) le_rfl)
  have hc : IsClosed {f : EuclideanRealL2 | 2*⟪f,e⟫_ℝ - ‖f‖^2 ≤ C} :=
    isClosed_le ((continuous_const.mul (continuous_id.inner continuous_const)).sub
      (continuous_norm.pow 2)) continuous_const
  have he : 2*⟪e,e⟫_ℝ - ‖e‖^2 ≤ C := by
    refine closure_minimal ?_ hc (denseRange_rareWeakPDETest_asLp e)
    rintro _ ⟨k,rfl⟩
    exact ht k
  rw [real_inner_self_eq_norm_sq] at he
  linarith only [he]

end Critical.Shield.Alarm.Selection

