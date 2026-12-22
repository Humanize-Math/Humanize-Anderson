import Critical.AlarmChart
import Critical.AlarmCorrection
import FixedMass.RareRayleighLimitPairings

/-! Compactness and the retained correction on a low Rayleigh
sequence. Only the Euclidean vector is selected. Convergence of all
tested corrections at positive limiting times is a consequence. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Filter
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

section Chart
variable (z : UnitTorus) (L : ℝ) [Fact (0 < L)] {s : ℝ}

theorem shift_free (hs : 0 < s) (u : UnitTorusL2) :
    freeCorrection 1 s zero_lt_one hs (torusTranslationIsometry z u) =
      torusTranslationIsometry z (freeCorrection 1 s zero_lt_one hs u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [freeCorrection_repr,Stay.repr_shift,Stay.repr_shift,freeCorrection_repr,mul_assoc]

theorem chart_correction (hs : 0 < s) {u : UnitTorusL2} (hu : unitTorusL2Conjugation u = u) :
    ⟪chart z L u,rareCenteredRealize
      (rareTorusCorrection L (1/L^2) (L^2*s)
        (div_pos zero_lt_one (sq_pos_of_pos (Fact.out : 0 < L)))
        (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hs)) (chart z L u)⟫_ℝ =
      (L^2)⁻¹*(⟪freeCorrection 1 s zero_lt_one hs u,u⟫_ℂ).re := by
  rw [chart_apply,rareCenteredUnitRealification_pairing L _ _ _
    (shift_real _ hu) (shift_real _ hu),rareTorusCorrection_rescale,inner_smul_right,
    Complex.re_ofReal_mul,LinearIsometryEquiv.inner_map_map,shift_free,
    LinearIsometryEquiv.inner_map_map,← Complex.conj_re ⟪_,u⟫_ℂ,inner_conj_symm]

end Chart

namespace Window
variable (a : Window)

def L := (Real.sqrt a.t)⁻¹

theorem lpos : 0 < a.L := inv_pos.mpr (Real.sqrt_pos.mpr a.pos)

theorem inv_sq : (a.L^2)⁻¹ = a.t := by
  rw [L,inv_pow,inv_inv,Real.sq_sqrt a.pos.le]

def view := @chart a.z a.L ⟨a.lpos⟩

theorem lift_pair (f : EuclideanRealL2) (u : UnitTorusL2) :
    (⟪a.view.adjoint f,u⟫_ℂ).re = ⟪f,a.view u⟫_ℝ :=
  @chart_lift a.z a.L ⟨a.lpos⟩ f u

theorem lift_norm (f : EuclideanRealL2) : ‖a.view.adjoint f‖ ≤ ‖f‖ := by
  refine (a.view.adjoint.le_opNorm f).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul_of_nonneg_right (@chart_norm a.z a.L ⟨a.lpos⟩) (norm_nonneg _)).trans_eq
    (one_mul _)

end Window

variable {b : ℕ → Window} {δ : ℝ} {e : EuclideanRealL2}

def Ray.image {a : Window} (p : Ray a δ) := a.view p.low.u

theorem Ray.norm {a : Window} (p : Ray a δ) (hr : unitTorusL2Conjugation p.low.u = p.low.u) :
    ‖p.image‖ = 1 :=
  (@chart_norm_eq a.z a.L ⟨a.lpos⟩ _ hr).trans p.low.unit

theorem Ray.small {a : Window} (p : Ray a δ) {B : ℝ}
    (hw : a.width ≤ B*Real.sqrt a.t) :
    (∫ x in (Metric.closedBall 0 (B+2))ᶜ, (p.image x)^2) ≤ 0 := by
  apply @chart_bounded a.z a.L ⟨a.lpos⟩ p.low.u
  filter_upwards [p.low.support] with x hx
  intro h
  apply hx
  intro hy
  apply h
  rw [Window.L,inv_inv]
  change dist x a.z ≤ _
  change dist x p.y ≤ _ at hy
  linarith only [hy,hw,p.near,dist_triangle x p.y a.z]

structure Rays {b : ℕ → Window} (p : ∀ n, Ray (b n) δ) (e : EuclideanRealL2) : Prop where
  size : ‖e‖ ≤ 1
  period : Tendsto (fun n => (b n).L) atTop atTop
  width : ∃ B, ∀ n, (b n).width ≤ B*Real.sqrt (b n).t
  matrix : ∃ (G : ℕ → KineticMatrix) (hg : ∀ n, matrixCube (G n) (1/8)),
    Tendsto G atTop (𝓝 1) ∧ ∀ n, (b n).a = matrixHeat (G n) (hg n)
  reality : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u
  weak : ∀ f, Tendsto (fun n => ⟪f,(p n).image⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ)

variable {p : ∀ n, Ray (b n) δ}

theorem extract_rays (hp : Tendsto (fun n => (b n).L) atTop atTop)
    {B : ℝ} (hw : ∀ n, (b n).width ≤ B*Real.sqrt (b n).t)
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hG : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (b n).a = matrixHeat (G n) (hg n))
    (hr : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      Rays (b := b ∘ ρ) (fun n => p (ρ n)) e := by
  obtain ⟨ρ,e,hρ,he,h⟩ := weak_chart (fun n => (b n).z) (fun n => (b n).L)
    (fun n => ⟨(b n).lpos⟩) (fun n => (p n).low.u) (fun n => (p n).low.unit.le)
  exact ⟨ρ,e,hρ,he,hp.comp hρ.tendsto_atTop,⟨B,fun n => hw (ρ n)⟩,
    ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩,
    fun n => hr (ρ n),h⟩

namespace Rays
variable (a : Rays p e)

include a

theorem sub {ρ : ℕ → ℕ} (hρ : StrictMono ρ) : Rays (b := b ∘ ρ) (fun n => p (ρ n)) e := by
  obtain ⟨B,hw⟩ := a.width
  obtain ⟨G,hg,hG,ha⟩ := a.matrix
  exact ⟨a.size,a.period.comp hρ.tendsto_atTop,⟨B,fun n => hw (ρ n)⟩,
    ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩,
    fun n => a.reality (ρ n),fun f => (a.weak f).comp hρ.tendsto_atTop⟩

theorem pair (f : EuclideanRealL2) : Tendsto (fun n =>
    (⟪(b n).view.adjoint f,((p n).low.u:UnitTorusL2)⟫_ℂ).re) atTop (𝓝 ⟪e,f⟫_ℝ) := by
  rw [real_inner_comm f e]
  simp only [Window.lift_pair]
  exact a.weak f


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

theorem corr {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {τ : ℝ} (ht : 0 < τ)
    (hts : Tendsto (fun n => s n / (b n).t) atTop (𝓝 τ)) :
    Tendsto (fun n => (b n).t *
      (⟪Screen.corr (b n).a (s n) (p n).low.u,((p n).low.u:UnitTorusL2)⟫_ℂ).re)
      atTop (𝓝 ⟪e,rareEuclideanCorrection ht e⟫_ℝ) := by
  obtain ⟨G,hg,hG,ha⟩ := a.matrix
  have h := scaled_corr hg hG hs (fun n => (b n).pos) ht hts
  refine (a.free hs ht hts).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun n => ?_) h)
  let u := ((p n).low.u:UnitTorusL2)
  let D := Screen.corr (matrixHeat (G n) (hg n)) (s n) - freeCorrection 1 (s n) zero_lt_one (hs n)
  rw [dist_comm,Real.dist_eq,← ha,← mul_sub,abs_mul,abs_of_pos (b n).pos,
    ← Complex.sub_re,← inner_sub_left,← ContinuousLinearMap.sub_apply]
  simp only [ha n]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (b n).pos.le
  have hu : ‖u‖ = 1 := (p n).low.unit
  exact (norm_inner_le_norm (𝕜 := ℂ) (D u) u).trans
    ((mul_le_mul_of_nonneg_right (D.le_opNorm u) (norm_nonneg u)).trans_eq
      (by rw [hu,mul_one,mul_one]))

theorem kernel {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {τ : ℝ} (ht : 0 < τ)
    (hts : Tendsto (fun n => s n / (b n).t) atTop (𝓝 τ)) :
    Tendsto (fun n =>
      let v := ((p n).low.u:UnitTorusL2)
      (b n).t * (⟪(Screen.corr (b n).a (s n) - Screen.corr (b n).a (b n).t) v,v⟫_ℂ).re)
      atTop (𝓝 ⟪e,(rareEuclideanCorrection ht - rareEuclideanCorrection zero_lt_one) e⟫_ℝ) := by
  have h := a.corr (fun n => (b n).pos) zero_lt_one
    (tendsto_const_nhds.congr' (.of_forall fun n => (div_self (b n).pos.ne').symm))
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,mul_sub,inner_sub_right]
  exact (a.corr hs ht hts).sub h

end Rays
end Critical.Shield.Alarm

