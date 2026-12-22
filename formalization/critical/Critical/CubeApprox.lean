import Critical.CubeProduct

/-! A common polynomial space for the retained Fourier waves gives
one projection for all the columns, including high frequencies. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

structure Approx (T : UnitTorusOperator) (r D : ℝ) where
  S : Submodule ℂ UnitTorusL2
  [finite : FiniteDimensional ℂ S]
  rank : (Module.finrank ℂ S:ℝ) ≤ r
  K : UnitTorusOperator
  range : ∀ u, K u ∈ S
  error : ColumnBound basis (T-K) D

variable {T A : UnitTorusOperator} {r B D : ℝ}

theorem project (S : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ S]
    (hr : (Module.finrank ℂ S:ℝ) ≤ r) (d : Grid 4 → ℝ)
    (hd : ∀ s : Finset (Grid 4), ∑ i ∈ s, d i ≤ D)
    (h : ∀ i, ∃ v ∈ S, ‖T (basis i) - v‖^2 ≤ d i) :
    Nonempty (Approx T r D) := by
  let K := S.subtypeL.comp (S.orthogonalProjection.comp T)
  refine ⟨{ S := S, rank := hr, K := K, range := fun u => (S.orthogonalProjection (T u)).2, error := ?_ }⟩
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hd s)
  obtain ⟨v,hv,he⟩ := h i
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) he
  change ‖T (basis i) - (S.orthogonalProjection (T (basis i)):UnitTorusL2)‖ ≤ _
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩
    (⟨v,hv⟩ : S)

theorem Approx.transfer (h : Approx T r D) (hc : ColumnBound basis A B)
    {a : ℝ} (ha : 0 < a) :
    ∃ V : Submodule ℂ UnitTorusL2, ∃ _ : FiniteDimensional ℂ V,
      (Module.finrank ℂ V:ℝ) ≤ r ∧ ∃ K : UnitTorusOperator, (∀ u, K u ∈ V) ∧
        NuclearTail (A.adjoint * T - K) ((a^2*B + a⁻¹^2*D)/2) 0 := by
  letI := h.finite
  let V := h.S.map A.adjoint.toLinearMap
  refine ⟨V,inferInstance,(Nat.cast_le.mpr (Submodule.finrank_map_le _ _)).trans h.rank,
    A.adjoint * h.K,fun u => ⟨h.K u,h.range u,rfl⟩,?_⟩
  rw [← mul_sub]
  exact product hc h.error ha

end Critical.Cube
