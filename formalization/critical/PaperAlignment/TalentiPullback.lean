import PaperAlignment.TalentiJacobian

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000


variable {B G : KineticMatrix}


variable {u : X → ℝ} {du : Fin 4 → X → ℝ}

/-- The gradient of u(Bᵀ x) has components (B ∇u)_i(Bᵀ x). -/
def pulled (h : B.det ≠ 0) (du : Fin 4 → X → ℝ) (i : Fin 4) :=
  along du (B i) ∘ change h

theorem pulled_mem (h : B.det ≠ 0) (hd : ∀ i, MemLp (du i) 2 volume) (i : Fin 4) :
    MemLp (pulled h du i) 2 volume :=
  change_mem h (along_mem hd _)

theorem pull_test (e : X ≃L[ℝ] X) (v : X) (f : X → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : X) :
    fderiv ℝ (f ∘ e.symm) (e x) (e v) = fderiv ℝ f x v := by
  have hh := (((hf.differentiable (by simp)) (e.symm (e x))).hasFDerivAt.comp
    (e x) e.symm.hasFDerivAt).fderiv
  rw [hh,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (e.symm (e x)) (e.symm (e v)) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]

theorem pulled_weak (h : B.det ≠ 0) (hu : MemLp u 2 volume)
    (hd : ∀ i, MemLp (du i) 2 volume) (hw : hasWeakGradient4 u du) :
    hasWeakGradient4 (u ∘ change h) (pulled h du) := by
  intro i f hf hc
  let e := change h
  let g := f ∘ e.symm
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp e.symm.contDiff
  have hg' : HasCompactSupport g := hc.comp_homeomorph e.symm.toHomeomorph
  have hi (x : X) : fderiv ℝ g (e x) (B i) = fderiv ℝ f x (Pi.single i 1) := by
    simpa only [e,g,change_basis] using pull_test e (Pi.single i 1) f hf x
  have he (x : X) : g (e x) = f x := by simp [g]
  have h₁ := change_integral h (fun x => u x * fderiv ℝ g x (B i))
  have h₂ := change_integral h (fun x => along du (B i) x * g x)
  change (∫ x, u (e x) * fderiv ℝ g (e x) (B i)) = _ at h₁
  change (∫ x, along du (B i) (e x) * g (e x)) = _ at h₂
  simp_rw [hi] at h₁
  simp_rw [he] at h₂
  rw [directional_weak hu hd hw _ _ hg hg',mul_neg,← h₂] at h₁
  exact h₁

end Critical.Modes.Anisotropic
