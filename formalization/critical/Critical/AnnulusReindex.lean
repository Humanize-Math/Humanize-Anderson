import Critical.AnnulusCells
import Critical.SeedVolume

/-! A countable sequence of orthogonal local cells suffices to realize
the selected closed Gaussian subspace as one copy of real L². -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularReindexFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]

theorem basis_nat {u : ℕ → E} (hu : Orthonormal ℝ u) :
    Nonempty (HilbertBasis ℕ ℝ E) := by
  obtain ⟨w,b,hw,_⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let v (i : ℕ) : w := ⟨u i,hw (mem_range_self i)⟩
  have hv : Function.Injective v := fun i j h =>
    hu.linearIndependent.injective (congrArg Subtype.val h)
  letI : Infinite w := Infinite.of_injective v hv
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i : w =>
    (denseRange_denseSeq E).exists_dist_lt (b i) (by norm_num : (0:ℝ) < 1/2))
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hh := dist_triangle_right (b i) (b j) (denseSeq E (f i))
    have hj := hf j
    rw [← he] at hj
    have hh' : dist (b i) (b j) < 1 := by linarith only [hf i,hj,hh]
    have hs := pow_lt_pow_left₀ hh' dist_nonneg (by decide : (2:ℕ) ≠ 0)
    rw [dist_eq_norm,norm_sub_sq_real,b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero hn] at hs
    norm_num at hs
  letI : Countable w := Function.Injective.countable hi
  letI : Denumerable w := Classical.choice (nonempty_denumerable w)
  let e := (Denumerable.eqv w).symm
  have hspan : ⊤ ≤ (Submodule.span ℝ (range (b ∘ e))).topologicalClosure := by
    rw [range_comp,e.surjective.range_eq,image_univ,b.dense_span]
  exact ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) hspan⟩

end Critical.Tangent.Cylindrical.Local

