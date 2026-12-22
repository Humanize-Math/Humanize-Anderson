import PaperAlignment.KineticCorrectionScale
import PaperAlignment.KineticJointExtend
import PaperAlignment.TalentiComparison

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionTransferStrongUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


variable {s : ℕ → ℝ} {σ : ℝ} {A : ℕ → KineticMatrix}

theorem scaled_strong
    (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (ha : ∀ n, matrixCube (A n) (1/8)) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (f : H) :
    Tendsto (fun n => (w n).t • Screen.corr (matrixHeat (A n) (ha n)) (s n)
      ((w n).view.adjoint f) - (w n).view.adjoint (correction h hp f)) atTop (𝓝 0) := by
  let F n := correctionProfile (timeRatio (w n) (hs n))
  have hf : Tendsto F atTop (𝓝 (correctionProfile ⟨σ,hp⟩)) :=
    (correctionProfile.continuous.tendsto _).comp (curve_limit w hs hp ht)
  have he (k : RareWeakPDETest) :
      Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint k.asLp) -
        (w n).view.adjoint (rareEuclideanCorrection hp k.asLp)) atTop (𝓝 0) := by
    simp only [F,free_apply]
    exact Window.free_strong hw hs hp ht k
  have hh := profile_limit h w ha hw hn hf (unitary h f)
    (rareEuclideanCorrection hp (unitary h f))
    (extend_profile w hf _ he (unitary h f))
  simp only [LinearIsometryEquiv.symm_apply_apply,F,corr_apply] at hh
  exact hh

/-- An arbitrary symmetric limit in the fixed cube is admissible.
The conclusion uses the original (moving) chart, without a change
of the torus lattice. -/
theorem arbitrary_cube (hg : matrixCube G (1/8)) (hg' : ∀ i j, G i j = G j i) :
    ∃ (B : KineticMatrix) (h : B.det ≠ 0), G = Bᵀ*B ∧
    ∀ (w : ℕ → Window) (A : ℕ → KineticMatrix) (s : ℕ → ℝ) (σ : ℝ),
      Tendsto (fun n => (w n).L) atTop atTop →
      ∀ ha : ∀ n, matrixCube (A n) (1/8), Tendsto A atTop (𝓝 G) →
      (∀ n, (w n).a = matrixHeat (A n) (ha n)) →
      (∀ n, 0 < s n) → ∀ hp : 0 < σ,
      Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ) → ∀ f : H,
      Tendsto (fun n => (w n).t • Screen.corr (w n).a (s n)
        ((w n).view.adjoint f) - (w n).view.adjoint (correction h hp f)) atTop (𝓝 0) := by
  obtain ⟨B,rfl⟩ := TwoLoop.Quadrature.gram hg hg'
  refine ⟨B,gram_nonsingular hg,rfl,?_⟩
  intro w A s σ hw ha hn ha' hs hp ht f
  simp_rw [ha']
  exact scaled_strong _ w hw ha hn hs hp ht f

#print axioms arbitrary_cube

end Transfer
end Critical.Modes.Anisotropic
