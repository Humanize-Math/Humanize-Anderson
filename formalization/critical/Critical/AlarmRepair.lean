import Critical.AlarmTalenti
import Critical.AlarmSquare
import Critical.AlarmLimit

/-! Only two test directions are needed for a low-energy trial. One
is one hundredth of its weak limit at the observation time. The other
is its image under the correction at a single earlier time. For the
second direction it suffices to control the marked norm from above. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Solution (h u f : EuclideanRealL2) {s : ℝ} (hs : 0 < s) where
  B : Coordinates 4 → ℝ
  μ : ℝ
  pos : 0 < μ
  nonnegative : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x
  four : MemLp (⇑u) 4 volume
  cost : Integrable (fun x => B x*u x)
  weak : hasWeakNegativeLaplacian4 u (fun x =>
    (f - rareEuclideanCorrection hs u : EuclideanRealL2) x + rareFormFirstSource h B μ u x)

variable {h u f e : EuclideanRealL2} {s t δ J : ℝ} {hs : 0 < s}

def Solution.profile (d : Solution h u f hs) : Profile h u f hs :=
  Classical.choice (Alarm.profile d.pos d.B d.nonnegative d.four d.cost d.weak)

theorem Solution.probe (d : Solution h u f (s := (1:ℝ)) zero_lt_one) (ht : TalentiSharpSobolev4)
    (hx : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq) :
    ⟪f,u⟫_ℝ ≤ 100*‖f‖^2 :=
  (d.profile.energy ht).probe hx (rareEuclideanCorrection_form_nonneg zero_lt_one u)
    (rare_baseline_free_form_lower _ d.profile.du d.profile.gradient)

theorem Solution.correction (d : Solution h u (rareEuclideanCorrection hs e) hs)
    (ht : TalentiSharpSobolev4) (hx : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq) :
    ⟪rareEuclideanCorrection hs e,u⟫_ℝ ≤ ⟪e,rareEuclideanCorrection hs e⟫_ℝ := by
  let a := d.profile.energy ht
  have hh := a.estimate hx
  have he := rareEuclideanCorrection_form_nonneg hs (e-u)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at he
  have hl := rareEuclideanCorrection_inner_symmetric hs e u
  change _ + ⟪u,rareEuclideanCorrection hs u⟫_ℝ ≤ ⟪u,rareEuclideanCorrection hs e⟫_ℝ at hh
  linarith only [hh,a.nonneg,he,hl,real_inner_comm u (rareEuclideanCorrection hs e)]

namespace Stage
variable {a : RealAxis.HeatSymbol} {A B : Hamiltonian} {S : Set UnitTorus}
  (d : Stage a A s δ)

theorem retain_relaxed (ht : 0 < t) (h : Low a B t (4/3*δ) S)
    (hi : ∀ u, Screen.form A u ≤ Screen.form B u) (p : UnitTorusL2) :
    d.test t h.u p + δ/(s/t)*‖(h.u:UnitTorusL2)-d.response t p‖^2 ≤ 8*δ := by
  have hb := mul_le_mul_of_nonneg_left (d.square (((t⁻¹:ℝ):ℂ) • p) h.u) ht.le
  rw [inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hb
  have he : ∀ x : ℝ, t*(t⁻¹*x) = x := fun x => mul_inv_cancel_left₀ ht.ne' x
  rw [mul_add,mul_sub,← mul_assoc, mul_comm t (2:ℝ),mul_assoc,he,he] at hb
  rw [test,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,
    show δ/(s/t) = t*(δ/s) by rw [div_div_eq_mul_div,mul_comm δ,mul_div_assoc]]
  have ha := h.energy
  have hc := mul_le_mul_of_nonneg_left (hi h.u) ht.le
  unfold response
  unfold Screen.level at hb ha
  linarith only [hb,ha,hc]



theorem first_square (hd : 0 < δ) (w : Low a A s (4/3*δ) S) (f : UnitTorusL2) :
    2*(⟪f,(w.u:UnitTorusL2)⟫_ℂ).re - (⟪f,d.response s f⟫_ℂ).re ≤ 8*δ := by
  have hh := (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg hd.le (div_pos d.pos d.pos).le) (sq_nonneg _))).trans
      (d.retain_relaxed d.pos w (fun _ => le_rfl) f)
  simpa only [test,sub_self,ContinuousLinearMap.zero_apply,inner_zero_left,
    Complex.zero_re,mul_zero,sub_zero] using hh

end Stage

private theorem restore {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ b : ℝ, 0 < b → ∃ d v : ℝ, 1 ≤ d+v ∧ d^2 ≤ 9*b ∧ v^2 ≤ C+b) :
    1 ≤ C := by
  by_contra! hC
  let a := 1-C
  have ha : 0 < a := sub_pos.mpr hC
  obtain ⟨d,v,hv,hd',hw⟩ := h (a^2/900) (by positivity)
  have he : d ≤ a/10 := le_of_sq_le_sq (by linarith only [hd']) (by positivity)
  have hg : (1-a/10)^2 ≤ v^2 :=
    pow_le_pow_left₀ (by unfold a; linarith only [hc]) (by linarith only [hv,he]) _
  unfold a at hg hw
  nlinarith only [hg,hw,hC,sq_nonneg (1-C)]

private theorem near {r d : ℝ} (hd : 0 < δ) (hr : 0 < r)
    {a : ℝ} (ha : -δ ≤ a) (hh : a+δ/r*d^2 ≤ 8*δ) :
    d^2 ≤ 9*r := by
  have he : δ/r*d^2 ≤ 9*δ := by linarith only [hh,ha]
  rw [div_mul_eq_mul_div,div_le_iff₀ hr] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [he]

variable {b : ℕ → Window}

/-- The diagonal sequence of centers may move. All scales are
in observation units. These are assertions about single real inputs. -/
structure EarlierTest (h e : EuclideanRealL2) {b : ℕ → Window} {δ : ℝ}
    (p : ∀ n, Ray (b n) (4/3*δ)) (η J : ℝ) where
  τ : ℝ
  pos : 0 < τ
  earlier : ∀ n, Earlier (b n) δ
  ratio : ∀ᶠ n in atTop, (earlier n).s/(b n).t ≤ η
  F : ℕ → UnitTorusL2
  u : EuclideanRealL2
  equation : Solution h u (rareEuclideanCorrection pos e) pos
  weak : Tendsto (fun n => (⟪F n,((p n).low.u:UnitTorusL2)⟫_ℂ).re) atTop
    (𝓝 ⟪e,rareEuclideanCorrection pos e⟫_ℝ)
  kernel : Tendsto (fun n =>
    let v := ((p n).low.u:UnitTorusL2)
    (b n).t*(⟪(Screen.corr (b n).a (earlier n).s - Screen.corr (b n).a (b n).t) v,v⟫_ℂ).re)
    atTop (𝓝 ⟪e,(rareEuclideanCorrection pos - rareEuclideanCorrection zero_lt_one) e⟫_ℝ)
  inverse : Tendsto (fun n => (⟪F n,(earlier n).stage.response (b n).t (F n)⟫_ℂ).re)
    atTop (𝓝 ⟪rareEuclideanCorrection pos e,u⟫_ℝ)
  marked : ∃ᶠ n in atTop, ‖(earlier n).stage.response (b n).t (F n)‖^2 ≤ J*‖e‖^2+η

theorem EarlierTest.distance {η : ℝ} {p : ∀ n, Ray (b n) (4/3*δ)}
    (d : EarlierTest h e p η J) (ht : TalentiSharpSobolev4)
    (hx : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq) (hd : 0 < δ) :
    ∃ x y : ℝ, 1 ≤ x+y ∧ x^2 ≤ 9*η ∧ y^2 ≤ J*‖e‖^2+η := by
  have hi := d.equation.correction ht hx
  have hp := rareEuclideanCorrection_form_nonneg zero_lt_one e
  have hh := ((d.weak.const_mul 2).sub d.inverse).sub d.kernel
  have hc : -δ < 2*⟪e,rareEuclideanCorrection d.pos e⟫_ℝ -
      ⟪rareEuclideanCorrection d.pos e,d.u⟫_ℝ -
      ⟪e,(rareEuclideanCorrection d.pos - rareEuclideanCorrection zero_lt_one) e⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right]
    linarith only [hi,hp,hd]
  obtain ⟨n,hv,h₁,h₂⟩ := (d.marked.and_eventually (d.ratio.and
    (hh.eventually (lt_mem_nhds hc)))).exists
  let v := (d.earlier n).stage.response (b n).t (d.F n)
  let w := ((p n).low.u:UnitTorusL2)
  refine ⟨‖w-v‖,‖v‖,?_,?_,hv⟩
  · have hs : ‖w‖ = 1 := (p n).low.unit
    simpa only [sub_add_cancel,hs] using norm_add_le (w-v) v
  · refine (near hd (div_pos (d.earlier n).stage.pos (b n).pos) ?_
      ((d.earlier n).stage.retain_relaxed (b n).pos
        (p n).low (d.earlier n).before (d.F n))).trans ?_
    · exact le_of_lt h₂
    · exact mul_le_mul_of_nonneg_left h₁ (by norm_num)

/-- A bounded number of earlier scales allows direct compactness;
otherwise use the marked estimate arbitrarily far back. -/
structure Repair (h : EuclideanRealL2) {b : ℕ → Window} {δ : ℝ}
    (p : ∀ n, Ray (b n) (4/3*δ)) (J : ℝ) where
  e : EuclideanRealL2
  u : EuclideanRealL2
  stage : ∀ n, Stage (b n).a (b n).A (b n).t δ
  F : ℕ → UnitTorusL2
  equation : Solution h u ((1/100:ℝ) • e) zero_lt_one
  weak : Tendsto (fun n => (⟪F n,((p n).low.u:UnitTorusL2)⟫_ℂ).re) atTop
    (𝓝 ⟪e,(1/100:ℝ) • e⟫_ℝ)
  inverse : Tendsto (fun n => (⟪F n,(stage n).response (b n).t (F n)⟫_ℂ).re)
    atTop (𝓝 ⟪(1/100:ℝ) • e,u⟫_ℝ)
  branch : ‖e‖ = 1 ∨ ∀ η : ℝ, 0 < η →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      Nonempty (EarlierTest h e (b := b ∘ ξ) (δ := δ) (fun n => p (ξ n)) η J)

theorem Repair.exclude {p : ∀ n, Ray (b n) (4/3*δ)} (d : Repair h p J)
    (ht : TalentiSharpSobolev4) (hx : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq)
    (hd : 0 < δ) (hj : 1 ≤ J) (hk : 8*δ*J < 1/100) : False := by
  have hm : 1 ≤ J*‖d.e‖^2 := by
    rcases d.branch with h|h
    · rwa [h,one_pow,mul_one]
    · refine restore (mul_nonneg (zero_le_one.trans hj) (sq_nonneg _)) ?_
      intro η hη
      obtain ⟨_,_,⟨a⟩⟩ := h η hη
      exact a.distance ht hx hd
  have he := d.equation.probe ht hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/100)] at he
  have hb := le_of_tendsto ((d.weak.const_mul 2).sub d.inverse)
    (.of_forall fun n => (d.stage n).first_square hd (p n).low (d.F n))
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hb
  have ht' : 1/100*‖d.e‖^2 ≤ 8*δ := by linarith only [he,hb]
  linarith only [hm,hk,mul_le_mul_of_nonneg_right ht' (zero_le_one.trans hj)]

end Critical.Shield.Alarm

