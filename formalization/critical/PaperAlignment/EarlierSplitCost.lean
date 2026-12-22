import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith

/-! Separate the transported functional from a bounded error by a dominated extension. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ

/-- A seminorm without an ambient normed topology. -/
structure Cost (p : E → ℝ) : Prop where
  scale : ∀ (c : ℝ) u, p (c • u) = |c| * p u
  add : ∀ u v, p (u+v) ≤ p u + p v

variable {p : E → ℝ} {q : F → ℝ}

theorem Cost.zero (h : Cost p) : p 0 = 0 := by
  simpa using h.scale 0 0

theorem Cost.neg (h : Cost p) (x : E) : p (-x) = p x := by
  simpa using h.scale (-1) x

theorem Cost.nonneg (h : Cost p) (x : E) : 0 ≤ p x := by
  have hh := h.add x (-x)
  rw [h.neg,add_neg_cancel,h.zero] at hh
  linarith

theorem Cost.sum (h : Cost p) {r : E → ℝ} (g : Cost r) : Cost (fun x => p x + r x) where
  scale := by intro c x; rw [h.scale,g.scale,mul_add]
  add := by intro x y; linarith only [h.add x y,g.add x y]

theorem Cost.factor (h : Cost p) {c : ℝ} (hc : 0 ≤ c) : Cost (fun x => c*p x) where
  scale := by intro a x;rw [h.scale,mul_left_comm]
  add := by intro x y;rw [←mul_add];exact mul_le_mul_of_nonneg_left (h.add x y) hc

theorem Cost.compose (h : Cost p) (L : F →ₗ[ℝ] E) : Cost (fun x => p (L x)) where
  scale := by intro c x;rw [map_smul,h.scale]
  add := by intro x y;rw [map_add];exact h.add _ _

theorem Cost.of_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →ₗ[ℝ] V) :
    Cost (fun x => ‖L x‖) where
  scale := by intro c x;rw [map_smul,norm_smul,Real.norm_eq_abs]
  add := by intro x y;rw [map_add];exact norm_add_le _ _

/-- Only use domination on the entire joint space of admissible
perturbations. The resulting functional is independent of the perturbation. -/
theorem split (hp : Cost p) (hq : Cost q)
    (J : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ x, L x ≤ q (J x) + p x) :
    ∃ B : F →ₗ[ℝ] ℝ, (∀ y, |B y| ≤ q y) ∧ ∀ x, |L x - B (J x)| ≤ p x := by
  let S := LinearMap.ker (LinearMap.snd ℝ E F)
  let A := (L.comp (LinearMap.fst ℝ E F)).toPMap S
  let V : E × F →ₗ[ℝ] F := J.comp (LinearMap.fst ℝ E F) + LinearMap.snd ℝ E F
  let N := fun z : E × F => q (V z) + p z.1
  have hn : Cost N := (hq.compose V).sum (hp.compose (LinearMap.fst ℝ E F))
  have hs : ∀ x : A.domain, A x ≤ N x := by
    intro x
    have hz : (x.val).2 = 0 := x.property
    change L x.val.1 ≤ q (J x.val.1 + x.val.2) + p x.val.1
    rw [hz,add_zero]
    exact h _
  obtain ⟨G,hG,hg⟩ := exists_extension_of_le_sublinear A N
    (fun c hc x => by rw [hn.scale,abs_of_pos hc]) hn.add hs
  have hm (x : E × F) : |G x| ≤ N x := by
    have hh := hg (-x)
    rw [map_neg,hn.neg] at hh
    exact abs_le.mpr ⟨neg_le.mp hh,hg x⟩
  let B := G.comp (LinearMap.inr ℝ E F)
  refine ⟨B,?_,?_⟩
  · intro y
    have hy : |G (0,y)| ≤ q (J 0+y)+p 0 := hm (0,y)
    rwa [map_zero,zero_add,hp.zero,add_zero] at hy
  intro x
  have he : G (x,0) = L x := hG ⟨(x,0),show (0:F) = 0 from rfl⟩
  have hh := hm ((x,0) - (0,J x))
  rw [map_sub,he] at hh
  change |L x - B (J x)| ≤ q (J (x-0) + (0-J x)) + p (x-0) at hh
  rwa [sub_zero,zero_sub,add_neg_cancel,hq.zero,zero_add] at hh

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
