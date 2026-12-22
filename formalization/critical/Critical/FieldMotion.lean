import Critical.ConvexField
import Critical.Secant
import Mathlib.Analysis.BoundedVariation

/-! A scalar test on a transported field in Lemma field. Each time
may have its own finite family of active directions. Differentiability
of the scalar test is obtained from its local Lipschitz regularity. -/
noncomputable section
namespace Critical.Secant
open Set Filter MeasureTheory Topology
open scoped NNReal Interval
set_option maxHeartbeats 850000

/-- Ten symmetric kinetic coordinates together with y, L and c. -/
abbrev FieldSpace := Fin 13 → ℝ

structure MotionChart (g : ℝ → ℝ) (B t : ℝ) where
  F : FieldSpace → ℝ
  γ : ℝ → FieldSpace
  s : Finset ℕ
  v : ℕ → FieldSpace
  w : ℕ → ℝ
  nonneg : ∀ i ∈ s, 0 ≤ w i
  total : ∑ i ∈ s, w i = 1
  directions : ∀ i ∈ s, Direction F (γ t) (v i) B
  localLip : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith K F U
  tangent : HasDerivAt γ (∑ i ∈ s, w i • v i) t
  agree : g =ᶠ[𝓝 t] (fun r => F (γ r))

structure Motion (g : ℝ → ℝ) (B : ℝ) : Prop where
  lip : LocallyLipschitz g
  chart : ∀ t ∈ Ioo (0:ℝ) 1, Nonempty (MotionChart g B t)

variable {g : ℝ → ℝ} {B t a : ℝ}

theorem MotionChart.bound (h : MotionChart g B t) (ha : HasDerivAt g a t) : |a| ≤ B :=
  convex_deriv h.s h.v h.w h.nonneg h.total h.directions h.localLip rfl h.tangent
    (ha.congr_of_eventuallyEq h.agree.symm)

namespace Motion

/-- A compact square suffices to get a uniform constant. Off its diagonal
continuity bounds the quotient locally, and on it we use the given
Lipschitz neighborhoods. -/
private theorem on_compact (h : LocallyLipschitz g) {s : Set ℝ} (hs : IsCompact s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g s := by
  let P (u : Set (ℝ × ℝ)) := ∃ K : ℝ≥0, ∀ z ∈ u, dist (g z.1) (g z.2) ≤ (K:ℝ)*dist z.1 z.2
  have hp : P (s ×ˢ s) := by
    refine (hs.prod hs).induction_on (p := P) ⟨0,fun _ hz => hz.elim⟩ ?_ ?_ ?_
    · rintro u v huv ⟨K,hK⟩
      exact ⟨K,fun z hz => hK z (huv hz)⟩
    · rintro u v ⟨K,hK⟩ ⟨L,hL⟩
      refine ⟨max K L,?_⟩
      rintro z (hz | hz)
      · exact (hK z hz).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
      · exact (hL z hz).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
    · rintro ⟨x,y⟩ _
      by_cases he : x = y
      · subst y
        obtain ⟨K,U,hU,hK⟩ := h x
        exact ⟨U ×ˢ U,mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU),
          K,fun z hz => hK.dist_le_mul _ hz.1 _ hz.2⟩
      · obtain ⟨n,hn⟩ := exists_nat_gt (dist (g x) (g y) / dist x y)
        let U := {z : ℝ × ℝ | dist (g z.1) (g z.2) < n * dist z.1 z.2}
        have hu : IsOpen U := isOpen_lt ((h.continuous.comp continuous_fst).dist
          (h.continuous.comp continuous_snd)) (continuous_const.mul
            (continuous_fst.dist continuous_snd))
        have hm : (x,y) ∈ U := (div_lt_iff₀ (dist_pos.mpr he)).mp hn
        refine ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hm),(n:ℝ≥0),?_⟩
        intro z hz
        rw [NNReal.coe_natCast]
        exact le_of_lt hz
  obtain ⟨K,hK⟩ := hp
  exact ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => hK (x,y) ⟨hx,hy⟩⟩

private theorem ae_deriv (h : LocallyLipschitz g) :
    ∀ᵐ t : ℝ, HasDerivAt g (deriv g t) t := by
  have hall (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Icc (-(n:ℝ)) n →
      DifferentiableWithinAt ℝ g (Icc (-(n:ℝ)) n) t := by
    obtain ⟨_,hk⟩ := on_compact h (isCompact_Icc (a := -(n:ℝ)) (b := n))
    exact hk.ae_differentiableWithinAt_of_mem_real
  filter_upwards [ae_all_iff.mpr hall] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  obtain ⟨ha,hb⟩ := abs_lt.mp hn
  have hu := Icc_mem_nhds ha hb
  exact ((ht n (mem_of_mem_nhds hu)).differentiableAt hu).hasDerivAt

theorem piece (h : Motion g B) : Piece g 0 B := by
  have hd := ae_deriv h.lip
  refine ⟨h.lip.continuous,on_compact h.lip isCompact_Icc,deriv g,hd,?_⟩
  have hn : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hd,hn] with t ht ht'
  intro hi
  rw [uIoc_of_le zero_le_one] at hi
  obtain ⟨b⟩ := h.chart t ⟨hi.1,lt_of_le_of_ne hi.2 ht'⟩
  rw [sub_zero,Real.norm_eq_abs]
  exact b.bound ht

end Motion
end Critical.Secant
