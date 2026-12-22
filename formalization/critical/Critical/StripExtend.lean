import Critical.TangentBlend
import Critical.StripField
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A common smooth physical velocity on a strip. Time and the frozen
anchor are parameters, so the velocity constraints live in a different
space from the base points. The permitted velocities may be unbounded. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

open scoped ContDiff
namespace StripField

def joint (v : StripField E) (x : ℝ × E × E) := v.v x.1 x.2

def Smooth (v : StripField E) : Prop :=
  ContDiff ℝ ∞ v.joint ∧ HasCompactSupport v.joint

theorem extend [FiniteDimensional ℝ E]
    {D : Set (ℝ × E × E)} (hD : IsCompact D) {U : Set E} (hU : Convex ℝ U) (hz : 0 ∈ U)
    (A : ℝ × E × E → Set E) (ha' : ∀ x, Convex ℝ (A x))
    (hs : ∀ x ∈ D, ∃ d ∈ U, ∀ᶠ y in 𝓝[D] x, d ∈ A y) :
    ∃ v : StripField E, v.Smooth ∧ (∀ x, v.joint x ∈ U) ∧ ∀ x ∈ D, v.joint x ∈ A x := by
  let W := {v : ℝ × E × E | v.2.1 ∈ U}
  let P (x : ℝ × E × E) := {v : ℝ × E × E | x ∈ D → v.2.1 ∈ A x}
  have hw : Convex ℝ W := fun _ h _ k _ _ ha hb ht => hU h k ha hb ht
  have hp (x) : Convex ℝ (P x) := fun _ h _ k _ _ ha hb ht hx =>
    (ha' x) (h hx) (k hx) ha hb ht
  have he (x) (hx : x ∈ D) :
      ∃ d ∈ W, Secant.Direction (fun _ => (0:ℝ)) x d 0 ∧ ∀ᶠ y in 𝓝 x, d ∈ P y := by
    obtain ⟨d,hd,hs'⟩ := hs x hx
    refine ⟨(0,d,0),hd,?_,eventually_nhdsWithin_iff.mp hs'⟩
    simp [Secant.Direction]
  obtain ⟨g,T,hg,hT,hz',hu,hh⟩ := Tangent.field hD hw 0 hz P hp he
  let f (x : ℝ × E × E) := (g x).2.1
  have hc : ContDiff ℝ ∞ f := hg.snd.fst
  have hK : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hT
    intro x hx
    by_contra ht
    exact hx (by simp [f,hz' x ht])
  obtain ⟨K,hL⟩ := hc.lipschitzWith_of_hasCompactSupport hK (by simp)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuous hc.continuous
  have hl (t : ℝ) : LipschitzWith K (fun p => f (t,p)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hh := hL.dist_le_mul (t,x) (t,y)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hh
    exact hh
  let v : StripField E :=
    ⟨fun t p => f (t,p), ⟨C,(norm_nonneg _).trans (hC 0)⟩,K,
      fun t p => hC (t,p),hl,fun p => hc.continuous.comp (continuous_id.prodMk continuous_const)⟩
  exact ⟨v,⟨hc,hK⟩,hu,fun x hx => (hh x hx).1 hx⟩

end StripField
end Critical.Trajectory
