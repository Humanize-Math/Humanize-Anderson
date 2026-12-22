import Critical.AlarmRays
import Critical.AlarmOrigin

/-! If the number of earlier mesh intervals stays bounded, the
microscopic amplitude bound controls the rescaled free energy.
At any arbitrarily small *fixed relative* time the free correction
then recovers the full norm of the weak profile. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

section Bound

variable {b : ℕ → Window} {δ : ℝ} {e : EuclideanRealL2} {p : ∀ n, Ray (b n) δ}

def free_energy (u : UnitTorusDomain) :=
  (⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re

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

theorem Rays.unit (a : Rays p e) {C : ℝ}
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

theorem kinetic_bound {a : Window} (u : Ray a δ) {Z : Type} [MeasurableSpace Z]
    (d : Sample Z) (ω : Z) (he : a.A = d.A ω) (hp : Principal d.ref)
    {K : ℝ} (hk : a.t*‖d.V ω‖ ≤ K) :
    a.t * free_energy u.low.u ≤ 4/3*(6*δ+K) := by
  have h := u.low.energy
  have hv := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) (d.V ω u.low.u) (u.low.u:UnitTorusL2)).trans
      (mul_le_mul_of_nonneg_right ((d.V ω).le_opNorm _) (norm_nonneg _)))
  rw [u.low.unit,mul_one,mul_one] at hv
  unfold Screen.level Screen.form at h
  simp only [he,Sample.apply,inner_add_left,Complex.add_re] at h
  unfold free_energy
  linarith only [h,hk,mul_le_mul_of_nonneg_left (hp u.low.u) a.pos.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hv).1 a.pos.le,
    mul_nonneg a.pos.le (Screen.corr_pos a.a a.pos u.low.u)]

end Bound

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {p : Course (Space Ω) m}

theorem Course.Origin.principal (h : p.Origin W φ L B) (k : ℕ) :
    Principal (p.pre k).ref := by
  obtain ⟨N,i,c,x,G,hG,hn,r,_,_,hp,_,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  have he := (m.rule W r a ⌊i.length⌋₊).principal r hn d k
  intro u
  have hy : ((physical W φ m L B N i c x hG hn r).pre k).ref.D =
      (matrixKinetic G hG).D := congrArg Kinetic.D he
  rw [hy]
  exact hp u

theorem Course.Origin.at_start (h : p.Origin W φ L B) :
    p.r.t 0 = micro L B p.i := by
  obtain ⟨_,_,_,_,_,_,_,r,_,_,_,_,_,rfl⟩ := h
  exact r.start

theorem Course.Origin.bounded_steps (h : p.Origin W φ L B) (k : ℕ) (hk : k < p.r.k)
    (j : ℕ) (hj : k ≤ j) (ω : Space Ω) :
    p.r.t (k+1)*‖(p.pre k).V ω‖ ≤ (1+q.setup.g)^(j+1)*q.setup.potential := by
  have hv := h.bounded k hk.le ω
  rw [← h.at_start] at hv
  have hg := q.setup.ratio
  have hr (l : ℕ) (hl : l ≤ p.r.k) : p.r.t l ≤ (1+q.setup.g)^l * p.r.t 0 := by
    induction l with
    | zero => simp
    | succ i ih =>
      refine (p.r.step i hl).2.trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hl)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hv (p.r.pos _).le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (p.r.pos _),mul_right_comm _ q.setup.potential]
  refine mul_le_mul_of_nonneg_right ((hr _ hk).trans ?_) q.setup.bound
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hj))
    (p.r.pos _).le

theorem bounded_ray_unit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {ω : ℕ → Space Ω} {δ : ℝ} {e : EuclideanRealL2}
    {r : ∀ n, Ray ((v n).site.window (ω n)) δ}
    (a : Rays r e) (hr : ∀ n, (v n).p.Origin W φ L B)
    (j : ℕ) (hj : ∀ᶠ n in atTop, (v n).j ≤ j) : ‖e‖ = 1 := by
  refine a.unit (C := 4/3*(6*δ+(1+q.setup.g)^(j+1)*q.setup.potential)) ?_
  filter_upwards [hj] with n hn
  exact kinetic_bound (r n) _ (ω n) rfl ((hr n).principal _)
    ((hr n).bounded_steps _ (v n).inside j hn _)

end Critical.Shield.Alarm

