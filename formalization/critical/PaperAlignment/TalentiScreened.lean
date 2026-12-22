import PaperAlignment.TalentiWeak

/-! The physical Euclidean L² isometry induced by x = Bᵀ y. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)




variable {s : ℝ} (hs : 0 < s) {v : H} {a : ℝ} {D : X → ℝ} {R : Form.Op}

structure Screen (v : H) (a : ℝ) (D : X → ℝ) (R : Form.Op) : Prop where
  positive : 0 < a
  nonnegative : ∀ᵐ x ∂μ, 0 ≤ D x
  four : ∀ f, MemLp (⇑(R f)) 4 μ
  added : ∀ f, Integrable (fun x => D x * R f x)
  equation : ∀ f, WeakElliptic (Bᵀ*B) (R f) (fun x =>
    (f - correction h hs (R f) : H) x + rareFormFirstSource v D a (R f) x)

theorem pull_four {u : H} (hu : MemLp (⇑u) 4 μ) : MemLp (⇑(unitary h u)) 4 μ :=
  ((change_mem h hu).const_mul (jac B)).ae_eq (unitary_coe h u).symm

theorem pull_added {u : H} (hu : Integrable (fun x => D x * u x)) :
    Integrable (fun x => (D ∘ change h) x * unitary h u x) := by
  refine ((integrable_pull h hu).const_mul (jac B)).congr ?_
  filter_upwards [unitary_coe h u] with x hx
  rw [hx,pullFun,Function.comp_apply]
  ring

theorem pull_source (f u v : H) (a : ℝ) (D : X → ℝ) :
    (fun x => (unitary h f - rareEuclideanCorrection hs (unitary h u) : H) x +
      rareFormFirstSource (potential h v) (D ∘ change h) a (unitary h u) x) =ᵐ[μ]
    pullFun h (fun x => (f - correction h hs u : H) x + rareFormFirstSource v D a u x) := by
  have he : unitary h (f - correction h hs u) =
      unitary h f - rareEuclideanCorrection hs (unitary h u) := by
    rw [map_sub,correction,revert_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [← he]
  filter_upwards [unitary_coe h (f-correction h hs u),potential_coe h v,unitary_coe h u]
    with x hx hv hu
  simp only [hx,hv,hu,pullFun,rareFormFirstSource,Function.comp_apply]
  ring

theorem pull_screen (hr : Screen h hs v a D R) :
    Form.Screened hs (potential h v) a (D ∘ change h) (transform h R) := by
  refine ⟨hr.positive,(quasi h).ae hr.nonnegative,?_,?_,?_⟩
  · intro f
    exact pull_four h (hr.four _)
  · intro f
    exact pull_added h (hr.added _)
  intro f
  obtain ⟨g,rfl⟩ := (unitary h).surjective f
  rw [transform_apply,LinearIsometryEquiv.symm_apply_apply]
  exact weak_pull h (unitary_coe h (R g)) (pull_source h hs g (R g) v a D) (hr.equation g)

end Critical.Modes.Anisotropic
