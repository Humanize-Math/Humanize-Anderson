import PAM4D.RG
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Time evolution of the finite vertex

Differentiation of the finite inverse in a normed algebra gives the
quadratic connector identity. This uses the finite inverse identity
throughout a neighborhood of the time being differentiated.
-/

open Filter
open scoped BigOperators Topology

namespace PAM4D

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Local evolution of the vertex on a differentiable propagator path
in a normed cutoff coefficient algebra. -/
theorem finiteVertex_hasDerivAt {N : ℕ} (U : R) {K : ℝ → R} {t : ℝ} {H : R}
    (hK : HasDerivAt K H t)
    (hNil : ∀ᶠ s in 𝓝 t, (U * K s) ^ N = 0) :
    HasDerivAt (fun s ↦ finiteVertex N U (K s))
      (finiteVertex N U (K t) * H * finiteVertex N U (K t)) t := by
  let V (s : ℝ) := finiteVertex N U (K s)
  let A (s : ℝ) := 1 - U * K s
  have hV : DifferentiableAt ℝ V t := by
    change DifferentiableAt ℝ (fun s ↦ finiteVertex N U (K s)) t
    simp only [finiteVertex_eq_sum]
    apply DifferentiableAt.sum
    intro j _
    exact (((differentiableAt_const (c := U)).mul hK.differentiableAt).pow j).mul
      (differentiableAt_const (c := U))
  have hA : HasDerivAt A (-(U * H)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : R)).sub (hK.const_mul U)
  have hidentity : (fun s ↦ A s * V s) =ᶠ[𝓝 t] fun _ ↦ U := by
    exact hNil.mono fun s hs ↦ mul_finiteVertex hs
  have hconst : HasDerivAt (fun s ↦ A s * V s) 0 t :=
    (hasDerivAt_const t U).congr_of_eventuallyEq hidentity
  have hEq : -(U * H) * V t + A t * deriv V t = 0 :=
    (hA.mul hV.hasDerivAt).unique hconst
  have hlin : A t * deriv V t = (U * H) * V t := by
    rw [neg_mul, neg_add_eq_sub, sub_eq_zero] at hEq
    exact hEq
  have hn : (U * K t) ^ N = 0 := hNil.self_of_nhds
  have hd : deriv V t = V t * H * V t := by
    calc
      _ = neumann N (U * K t) * (A t * deriv V t) := by
        rw [← mul_assoc, show neumann N (U * K t) * A t = 1 from neumann_mul_one_sub hn, one_mul]
      _ = V t * H * V t := by
        rw [hlin, ← mul_assoc, ← mul_assoc]
        rfl
  rw [← hd]
  exact hV.hasDerivAt

end PAM4D
