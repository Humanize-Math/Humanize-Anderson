import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex combinations of the physical directions in Lemma field.
The estimate in an original direction is valid at nearby base points.
This is what permits telescoping even when F has no derivative at x. -/
noncomputable section
namespace Critical.Secant
open Filter Topology
open scoped NNReal
set_option maxHeartbeats 650000

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Direction (F : E → ℝ) (x v : E) (B : ℝ) : Prop :=
  ∀ᶠ p : E × ℝ in 𝓝 (x,0), |F (p.1 + p.2 • v) - F p.1| ≤ B * |p.2|

variable {F : E → ℝ} {x u v : E} {B C : ℝ} {γ : ℝ → E} {t a : ℝ}

namespace Direction

theorem of_nhds {U : Set E} {δ : ℝ} (hU : U ∈ 𝓝 x) (hδ : 0 < δ)
    (h : ∀ y ∈ U, ∀ h : ℝ, |h| < δ → |F (y + h • v) - F y| ≤ B * |h|) :
    Direction F x v B := by
  have hx : Tendsto Prod.fst (𝓝 (x,(0:ℝ))) (𝓝 x) := continuous_fst.tendsto _
  have hh : Tendsto Prod.snd (𝓝 (x,(0:ℝ))) (𝓝 (0:ℝ)) := continuous_snd.tendsto _
  filter_upwards [hx hU,hh (Metric.ball_mem_nhds _ hδ)] with p hp hq
  exact h p.1 hp p.2 (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,Set.mem_preimage] using hq)

theorem add (hu : Direction F x u B) (hv : Direction F x v C) :
    Direction F x (u+v) (B+C) := by
  let T (p : E × ℝ) := (p.1 + p.2 • u,p.2)
  have hc : Continuous T := (continuous_fst.add
    (continuous_snd.smul continuous_const)).prodMk continuous_snd
  have ht : Tendsto T (𝓝 (x,0)) (𝓝 (x,0)) := by simpa [T] using hc.tendsto (x,0)
  filter_upwards [hu,ht.eventually hv] with p hp hq
  change |F (p.1 + p.2 • u + p.2 • v) - F (p.1 + p.2 • u)| ≤ C * |p.2| at hq
  rw [smul_add,← add_assoc,add_mul,add_comm (B * _)]
  exact (abs_sub_le _ (F (p.1 + p.2 • u)) _).trans (add_le_add hq hp)

theorem smul {w : ℝ} (hv : Direction F x v B) (hw : 0 ≤ w) :
    Direction F x (w • v) (w*B) := by
  let T (p : E × ℝ) := (p.1,p.2*w)
  have hc : Continuous T := continuous_fst.prodMk (continuous_snd.mul continuous_const)
  have ht : Tendsto T (𝓝 (x,0)) (𝓝 (x,0)) := by simpa [T] using hc.tendsto (x,0)
  filter_upwards [ht.eventually hv] with p hp
  change |F (p.1 + (p.2*w) • v) - F p.1| ≤ B * |p.2*w| at hp
  rw [smul_smul]
  exact hp.trans_eq (by rw [abs_mul,abs_of_nonneg hw]; ring)

theorem convex (s : Finset ι) (v : ι → E) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (hd : ∀ i ∈ s, Direction F x (v i) B) :
    Direction F x (∑ i ∈ s, w i • v i) B := by
  classical
  suffices Direction F x (∑ i ∈ s, w i • v i) ((∑ i ∈ s, w i)*B) by
    rwa [hs,one_mul] at this
  clear hs
  induction s using Finset.induction_on with
  | empty => simp [Direction]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul]
    exact ((hd i (Finset.mem_insert_self i s)).smul (hw i (Finset.mem_insert_self i s))).add
      (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
        (fun j hj => hd j (Finset.mem_insert_of_mem hj)))

/-- Transfer a straight directional bound to a curve with the same
tangent. Only differentiability of the scalar restriction is used. -/
theorem along (hd : Direction F x v B)
    (hl : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U)
    (hx : γ t = x) (hγ : HasDerivAt γ v t)
    (ha : HasDerivAt (fun r => F (γ r)) a t) : |a| ≤ B := by
  subst x
  obtain ⟨K,U,hU,hK⟩ := hl
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun r => γ (t+r)) (𝓝[≠] (0:ℝ)) (𝓝 (γ t)) := by
    have h₁ := h₀.const_add t
    rw [add_zero] at h₁
    exact hγ.continuousAt.tendsto.comp h₁
  have ht : Tendsto (fun r : ℝ => γ t + r • v) (𝓝[≠] 0) (𝓝 (γ t)) := by
    simpa only [zero_smul,add_zero] using (h₀.smul_const v).const_add (γ t)
  have hp : Tendsto (fun r : ℝ => (γ t,r)) (𝓝[≠] 0) (𝓝 (γ t,0)) :=
    tendsto_const_nhds.prodMk_nhds h₀
  have herr := tendsto_iff_norm_sub_tendsto_zero.mp hγ.tendsto_slope_zero
  have hlim := (herr.const_mul (K:ℝ)).const_add B
  rw [mul_zero,add_zero] at hlim
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto ha.tendsto_slope_zero.norm hlim
  filter_upwards [hg hU,ht hU,hp.eventually hd,self_mem_nhdsWithin] with r hr hs he hn
  have hr₀ : r ≠ 0 := hn
  have hlip := hK.dist_le_mul _ hr _ hs
  rw [Real.dist_eq,dist_eq_norm] at hlip
  have hh : |F (γ (t+r)) - F (γ t)| ≤
      K * ‖γ (t+r) - (γ t + r • v)‖ + B*|r| :=
    (abs_sub_le _ (F (γ t + r • v)) _).trans (add_le_add hlip he)
  have hsub : r⁻¹ • (γ (t+r) - γ t) - v = r⁻¹ • (γ (t+r) - (γ t + r • v)) := by
    conv_rhs => rw [← sub_sub,smul_sub,inv_smul_smul₀ hr₀]
  change ‖r⁻¹ • (F (γ (t+r)) - F (γ t))‖ ≤ B + (K:ℝ) * ‖r⁻¹ • (γ (t+r) - γ t) - v‖
  rw [hsub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq ?_
  have hi : |r⁻¹| * |r| = 1 := by rw [← abs_mul,inv_mul_cancel₀ hr₀,abs_one]
  rw [mul_add,mul_left_comm _ B,hi,mul_one]
  ring

end Direction

theorem convex_deriv (s : Finset ι) (v : ι → E) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hd : ∀ i ∈ s, Direction F x (v i) B)
    (hl : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U)
    (hx : γ t = x) (hγ : HasDerivAt γ (∑ i ∈ s, w i • v i) t)
    (ha : HasDerivAt (fun r => F (γ r)) a t) : |a| ≤ B :=
  (Direction.convex s v w hw hs hd).along hl hx hγ ha

end Critical.Secant
