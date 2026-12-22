import Critical.RadialSweep
import Critical.ScoreNoiseChoice

/-! Continuity in the physical mass of both variational tests, with
no spatial regularity required of the bank of probes. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

namespace VaryMass
variable {Z : Type} [MeasurableSpace Z] {a : RealAxis.HeatSymbol} {t δ : ℝ}

theorem rayleigh_two (a : RealAxis.HeatSymbol) (ht : 0 < t)
    {b c : Sample Z} (he : b.ref.D = c.ref.D) (r : ℝ) (u : Z) (x : UnitTorus) :
    |Screen.rayleigh a (Screen.form (b.A u)) t (testing r x) -
      Screen.rayleigh a (Screen.form (c.A u)) t (testing r x)| ≤ t * ‖b.V u - c.V u‖ := by
  let M := max ‖b.V u‖ ‖c.V u‖
  have low (d : Sample Z) (h : ‖d.V u‖ ≤ M) :
      Screen.Lower a (Screen.form (d.A u)) t (-M*t) := by
    intro w
    rw [mul_div_cancel_right₀ _ ht.ne']
    exact (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)).trans (Graph.lower d a ht u w)
  have hh : FormError (b.A u) (c.A u) t (t*‖b.V u-c.V u‖) (testing r x) := by
    intro w _
    have hw := Local.quad_bound (b.V u-c.V u) (w : UnitTorusL2)
    rw [Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re] at hw
    rw [Screen.form,Screen.form,b.apply,c.apply,he,inner_add_left,inner_add_left,
      Complex.add_re,Complex.add_re,add_sub_add_left_eq_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw ht.le
  exact hh.rayleigh a ht (by positivity) (low b (le_max_left _ _)) (low c (le_max_right _ _))

theorem reading_two (ht : 0 < t) (hd : 0 < δ)
    {b c : Sample Z} (he : b.ref.D = c.ref.D) (u : Z) (S : Set UnitTorus) (p : UnitTorusL2)
    (hb : Screen.Lower a (Screen.form (b.A u)) t δ)
    (hc : Screen.Lower a (Screen.form (c.A u)) t δ) :
    |Local.reading a (b.A u) t S p - Local.reading a (c.A u) t S p| ≤
      (t*‖p‖^2/δ^2) * ‖b.V u-c.V u‖ := by
  have hs : b.A u = Local.shift (c.A u) (b.V u - c.V u) := by
    ext w : 1
    rw [Local.shift_apply,b.apply,c.apply,he,ContinuousLinearMap.sub_apply]
    abel
  rw [hs] at hb ⊢
  exact Local.reading_lipschitz S p ht hd hc _ hb

variable {X : Type} [TopologicalSpace X] {D : Set X} {b : X → Sample Z}

theorem by_norm {U : X → UnitTorusOperator} {f : X → ℝ} (h : ContinuousOn U D) (K : ℝ)
    (hu : ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ K * ‖U x - U y‖) :
    ContinuousOn f D := by
  intro y hy
  have ht : Tendsto (fun x => K * ‖U x - U y‖) (𝓝[D] y) (𝓝 (K * ‖U y - U y‖)) :=
    tendsto_const_nhds.mul (((h y hy).tendsto.sub tendsto_const_nhds).norm)
  rw [sub_self,norm_zero,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_eq_abs]
  exact hu x hx y hy

theorem decide_cont (v : Probes) (ht : 0 < t) (r R H d : ℝ) (hd : 0 < δ) (u : Z)
    (he : ∀ x ∈ D, ∀ y ∈ D, (b x).ref.D = (b y).ref.D)
    (hc : ContinuousOn (fun x => (b x).V u) D)
    (hg : ∀ x ∈ D, Screen.Lower a (Screen.form ((b x).A u)) t δ) (z : UnitTorus) :
    ContinuousOn (fun x => (v.choice (b x) a ht r R H d).F u z) D := by
  have hf : ContinuousOn (fun x => v.run (b x) a t R u z) D := by
    apply score_smooth.continuous.comp_continuousOn
    refine continuousOn_pi.mpr fun i => by_norm hc (t*‖v.p i z‖^2/δ^2) ?_
    intro x hx y hy
    exact reading_two ht hd (he x hx y hy) u _ _ (hg x hx) (hg y hy)
  have hr : ContinuousOn (fun x => Screen.rayleigh a (Screen.form ((b x).A u)) t (testing r z)) D :=
    by_norm hc t (fun x hx y hy => rayleigh_two a ht (he x hx y hy) r u z)
  have h₁ := (first_smooth H).continuous.comp_continuousOn hf
  have h₂ := (second_smooth d).continuous.comp_continuousOn hr
  exact h₁.add ((continuousOn_const.sub h₁).mul h₂)

end VaryMass
end Critical.Shield
