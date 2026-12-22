import PaperAlignment.KineticRays
import Critical.AlarmRayNorm

/-! Unit norm of the limit in the bounded-depth case. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionNormBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {b : ℕ → Window} {δ : ℝ} {e : EuclideanRealL2} {F : KineticMatrix}

open Seed
namespace CubeRays
variable {p : ∀ n, Ray (b n) δ} (a : CubeRays F p e)
include a

theorem free {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {τ : ℝ} (ht : 0 < τ)
    (hts : Tendsto (fun n => s n / (b n).t) atTop (𝓝 τ)) :
    Tendsto (fun n => (b n).t *
      (⟪freeCorrection 1 (s n) zero_lt_one (hs n) (p n).low.u,((p n).low.u:UnitTorusL2)⟫_ℂ).re)
      atTop (𝓝 ⟪e,rareEuclideanCorrection ht e⟫_ℝ) := by
  let L n := (b n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(b n).lpos⟩
  have hm (n) : 0 < 1 / L n ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (b n).lpos)
  have hc (n) : 0 < L n ^ 2 * s n := mul_pos (sq_pos_of_pos (b n).lpos) (hs n)
  have hy : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp a.period).inv_tendsto_atTop
  have hh : Tendsto (fun n => L n ^ 2 * s n) atTop (𝓝 τ) := by
    refine hts.congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (b n).inv_sq,inv_inv,mul_comm]
  have hn (n) := ((p n).norm (a.reality n)).le
  obtain ⟨B,hB⟩ := a.width
  have h := tendsto_rareCenteredCorrection_of_tight_weak L _ _ hL hm hc ht a.period hy hh
    (fun n => (p n).image) e zero_le_one hn a.weak (fun ε hε =>
      ⟨B+2,.of_forall fun n => ((p n).small (hB n)).trans_lt (sq_pos_of_pos hε)⟩)
  refine (tendsto_rareWeakStrong_inner _ _ _ _ hn a.weak h).congr' (.of_forall fun n => ?_)
  exact (@chart_correction (b n).z (L n) (hL n) (s n) (hs n) _ (a.reality n)).trans
    (congrArg (fun t => t * _) (b n).inv_sq)


end CubeRays

private theorem restore_unit {x C : ℝ} (h : ∀ s : ℝ, 0 < s → 1 ≤ s*C+x) : 1 ≤ x := by
  by_contra! hlt
  let s := (1-x) / (|C|+1)
  have he : 0 < s := div_pos (sub_pos.mpr hlt) (by positivity)
  have ha : s * (|C|+1) = 1-x := div_mul_cancel₀ _ (by positivity)
  linarith only [h s he,he,ha,mul_le_mul_of_nonneg_left (le_abs_self C) he.le]

private theorem recover {u : UnitTorusDomain} (hu : ‖(u:UnitTorusL2)‖ = 1)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {C : ℝ} (hc : t * free_energy u ≤ C) :
    1 ≤ s*C + s*(t*(⟪freeCorrection 1 (s*t) zero_lt_one (mul_pos hs ht) u,
      (u:UnitTorusL2)⟫_ℂ).re) := by
  have hh := regularizedFree_re_inner_ge zero_lt_one (mul_pos hs ht) u
  rw [← inner_conj_symm,Complex.conj_re,regularizedFree,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    inner_add_left,Complex.add_re,hu,one_pow,mul_one] at hh
  have hl := mul_le_mul_of_nonneg_left hh (mul_pos hs ht).le
  rw [mul_inv_cancel₀ (mul_pos hs ht).ne'] at hl
  unfold free_energy at hc
  linarith only [hl,mul_le_mul_of_nonneg_left hc hs.le]


theorem CubeRays.unit {p : ∀ n, Ray (b n) δ} (a : CubeRays F p e) {C : ℝ}
    (hc : ∀ᶠ n in atTop, (b n).t*free_energy (p n).low.u ≤ C) : ‖e‖ = 1 := by
  have hu : 1 ≤ ‖e‖^2 := by
    refine restore_unit (C := C) fun s hs => ?_
    have hl := a.free (fun n => mul_pos hs (b n).pos) hs
      (tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_right₀ _ (b n).pos.ne').symm))
    refine le_trans (ge_of_tendsto ((hl.const_mul s).const_add (s*C)) ?_) (add_le_add le_rfl ?_)
    · filter_upwards [hc] with n hn
      exact recover (p n).low.unit (b n).pos hs hn
    · have h := (real_inner_le_norm e (rareEuclideanCorrection hs e)).trans
        (mul_le_mul_of_nonneg_left ((rareEuclideanCorrection hs).le_opNorm _) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (rareEuclideanCorrection_norm_le hs) (norm_nonneg _))
        (norm_nonneg _))) hs.le).trans_eq ?_
      field_simp
      exact (sq _).symm
  exact le_antisymm a.size (by nlinarith only [hu,norm_nonneg e])

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {p : Course (Space Ω) m}


theorem bounded_cube_unit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {ξ₀ : ℕ → Space Ω} {δ : ℝ} {e : EuclideanRealL2}
    {r : ∀ n, Ray ((v n).site.window (ξ₀ n)) δ}
    (a : CubeRays F r e) (hr : ∀ n, (v n).p.Origin W φ L B)
    (j : ℕ) (hj : ∀ᶠ n in atTop, (v n).j ≤ j) : ‖e‖ = 1 := by
  refine a.unit (C := 4/3*(6*δ+(1+q.setup.g)^(j+1)*q.setup.potential)) ?_
  filter_upwards [hj] with n hn
  exact kinetic_bound (r n) _ (ξ₀ n) rfl ((hr n).principal _)
    ((hr n).bounded_steps _ (v n).inside j hn _)


end Critical.Modes.Anisotropic
