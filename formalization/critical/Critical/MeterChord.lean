import Critical.MeterEnvelope
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A chain rule for signed short chords at a moving base. -/
noncomputable section
namespace Critical.Shield
open Filter Topology
set_option maxHeartbeats 260000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℕ → ℝ} {a b : ℕ → E} {x v : E}

structure Chord (θ : ℕ → ℝ) (a b : ℕ → E) (x v : E) : Prop where
  ne : ∀ᶠ n in atTop, θ n ≠ 0
  fst : Tendsto a atTop (𝓝 x)
  snd : Tendsto b atTop (𝓝 x)
  vel : Tendsto (fun n => (θ n)⁻¹ • (a n-b n)) atTop (𝓝 v)

namespace Chord
variable (h : Chord θ a b x v)
include h

theorem bound : ∀ᶠ n in atTop, ‖a n-b n‖ ≤ |θ n| * (‖v‖+1) := by
  filter_upwards [h.vel.norm.eventually (gt_mem_nhds (lt_add_one _)),h.ne] with n hn ht
  change ‖(θ n)⁻¹ • (a n-b n)‖ < ‖v‖+1 at hn
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr ht)] at hn
  exact hn.le

theorem map {f : E → F} {D : E →L[ℝ] F} (hd : HasStrictFDerivAt f D x) :
    Chord θ (fun n => f (a n)) (fun n => f (b n)) (f x) (D v) := by
  let L := ‖v‖+1
  have hl : 0 < L := by unfold L; positivity
  have he : Tendsto (fun n => (θ n)⁻¹ •
      (f (a n) - f (b n) - D (a n-b n))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let r := ε/2/L
    have hr : 0 < r := by unfold r; positivity
    filter_upwards [h.bound,h.ne,(h.fst.prodMk_nhds h.snd).eventually (hd.isLittleO.def hr)]
      with n hn ht hp
    change ‖f (a n) - f (b n) - D (a n-b n)‖ ≤ r*‖a n-b n‖ at hp
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr ht)]
    apply (hp.trans (mul_le_mul_of_nonneg_left hn hr.le)).trans_lt
    rw [mul_left_comm r,show r*(‖v‖+1) = ε/2 from div_mul_cancel₀ _ hl.ne']
    exact mul_lt_mul_of_pos_left (half_lt_self hε) (abs_pos.mpr ht)
  refine ⟨h.ne,hd.continuousAt.tendsto.comp h.fst,hd.continuousAt.tendsto.comp h.snd,?_⟩
  have hh := he.add ((D.continuous.tendsto v).comp h.vel)
  rw [zero_add] at hh
  apply hh.congr
  intro n
  rw [Function.comp_apply,map_smul,smul_sub,sub_add_cancel]

theorem pair {c d : ℕ → F} {y u : F} (g : Chord θ c d y u) :
    Chord θ (fun n => (a n,c n)) (fun n => (b n,d n)) (x,y) (v,u) :=
  ⟨h.ne,h.fst.prodMk_nhds g.fst,h.snd.prodMk_nhds g.snd,h.vel.prodMk_nhds g.vel⟩

omit h in
theorem finite {I : Type*} [Fintype I] {c d : ℕ → I → ℝ} {y u : I → ℝ}
    (hne : ∀ᶠ n in atTop, θ n ≠ 0)
    (g : ∀ i, Chord θ (fun n => c n i) (fun n => d n i) (y i) (u i)) :
    Chord θ c d y u :=
  ⟨hne,tendsto_pi_nhds.mpr fun i => (g i).fst,tendsto_pi_nhds.mpr fun i => (g i).snd,
    tendsto_pi_nhds.mpr fun i => (g i).vel⟩

omit h in
theorem directional (v : E) {x : E} (hn : ∀ᶠ n in atTop, θ n ≠ 0)
    (hθ : Tendsto θ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 x)) :
    Chord θ (fun n => b n + θ n • v) b x v := by
  refine ⟨hn,by simpa using hb.add (hθ.smul (tendsto_const_nhds (x := v))),hb,?_⟩
  apply (tendsto_const_nhds (x := v)).congr'
  filter_upwards [hn] with n h'
  rw [add_sub_cancel_left,inv_smul_smul₀ h']

end Chord
end Critical.Shield
