import Critical.AlarmLinearTests
import Critical.AlarmKernelTests

/-! Compact tests against the positive correction pass to the massless
limit without assuming tightness of the tested response. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace TestingScale
variable {w : ℕ → Window} (d : TestingScale w) {u : ℕ → UnitTorusDomain}
    {v : EuclideanRealL2} {C σ : ℝ} {s : ℕ → ℝ}

include d in
theorem free_pair (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun n => (w n).t *
      (⟪freeCorrection 1 (s n) zero_lt_one (hs n) ((w n).view.adjoint k.asLp),
        (u n:UnitTorusL2)⟫_ℂ).re) atTop (𝓝 ⟪k.asLp,rareEuclideanCorrection hp v⟫_ℝ) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hm (n) : 0 < 1 / L n ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (w n).lpos)
  have hc (n) : 0 < L n ^ 2 * s n := mul_pos (sq_pos_of_pos (w n).lpos) (hs n)
  have hy : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp d.period).inv_tendsto_atTop
  have hh : Tendsto (fun n => L n ^ 2 * s n) atTop (𝓝 σ) := by
    refine ht.congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm]
  have h := tendsto_rareCenteredCorrection L _ _ hL hm hc hp d.period hy hh k.asLp
  have hb (n) : ‖(w n).view (u n)‖ ≤ C :=
    (@chart_le (w n).z (L n) (hL n) _).trans (hu n)
  rw [rareEuclideanCorrection_inner_symmetric]
  refine (tendsto_inner_of_strong_left_weak_right ((norm_nonneg _).trans (hu 0))
    (.of_forall hb) h hw).congr' ?_
  filter_upwards [eventually_support_subset_rareCenteredOpenCell d.period k] with n hn
  obtain ⟨hr,he⟩ := (w n).real_test k hn
  have hd := (w n).corr_lift (hs n) hr
  rw [he] at hd
  rw [← re_scaled,hd,Window.lift_pair]

include d in
theorem corr_pair {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (w n).a = matrixHeat (G n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun n => (w n).t *
      (⟪(w n).view.adjoint k.asLp,Screen.corr (w n).a (s n) (u n)⟫_ℂ).re)
      atTop (𝓝 ⟪k.asLp,rareEuclideanCorrection hp v⟫_ℝ) := by
  let D n := Screen.corr (matrixHeat (G n) (hg n)) (s n) -
    freeCorrection 1 (s n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => (w n).t * ‖D n‖ * ‖k.asLp‖ * C) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using
      ((scaled_corr hg hn hs (fun n => (w n).pos) hp ht).mul_const ‖k.asLp‖).mul_const C
  refine (d.free_pair hs hp ht hu hw k).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (w n).pos,
    Screen.corr,← RealAxis.HeatSymbol.sym_L,← Complex.sub_re,← inner_sub_left,
    ← ContinuousLinearMap.sub_apply,ha]
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (w n).pos.le
  let q := (w n).view.adjoint k.asLp
  refine (norm_inner_le_norm (𝕜 := ℂ) (D n q) (u n:UnitTorusL2)).trans ?_
  refine ((mul_le_mul_of_nonneg_right ((D n).le_opNorm _) (norm_nonneg _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((w n).lift_norm _) (hu _)
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem corr_size (a : RealAxis.HeatSymbol) {r : ℝ} (hr : 0 < r) :
    ‖Screen.corr a r‖ ≤ r⁻¹ := by
  have hh (t : ℝ) : ‖a.L t‖ ≤ (RealAxis.HeatSymbol.time t)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr hr),
    Real.sq_sqrt hr.le] using hh (-Real.log (Real.sqrt r))

theorem correction {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (w n).a = matrixHeat (G n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun i => (w i.2).t *
      (⟪d.test k i,Screen.corr (w i.2).a (s i.2) (u i.2)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.asLp,rareEuclideanCorrection hp v⟫_ℝ) := by
  have hh : Tendsto (fun i => ‖d.test k i - (w i.2).view.adjoint k.asLp‖ *
      (s i.2/(w i.2).t)⁻¹ * C) rareIteratedLimit (𝓝 0) := by
    simpa only [norm_zero,zero_mul,Function.comp_def] using
      ((d.remove k).norm.mul ((ht.comp iterated_second).inv₀ hp.ne')).mul_const C
  refine ((d.corr_pair hg hn ha hs hp ht hu hw k).comp iterated_second).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun i => ?_) hh)
  simp only [Function.comp_apply]
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (w i.2).pos,← Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left (dist_re _ _ _) (w i.2).pos.le).trans ?_
  have hb : ‖Screen.corr (w i.2).a (s i.2) (u i.2)‖ ≤ (s i.2)⁻¹ * C :=
    ((Screen.corr (w i.2).a (s i.2)).le_opNorm _).trans
      (mul_le_mul (corr_size _ (hs _)) (hu _) (norm_nonneg _) (inv_nonneg.mpr (hs _).le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    (w i.2).pos.le).trans_eq ?_
  rw [inv_div,div_eq_mul_inv]
  ring

end TestingScale
end Critical.Shield.Alarm

