import Critical.NodeMeasurable
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Completeness of the successively selected modes

A nonzero vector orthogonal to every mode would give a common positive
lower bound on every successive eigenvalue. Testing the difference of two
images against the first mode then contradicts compactness.
-/

noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {T : Operator} {v : ℕ → UnitTorusL2} {e : ℕ → ℝ}

private theorem distance_lower (ho : Orthonormal ℂ v)
    (he : ∀ i, T (v i) = (e i : ℂ) • v i) {i j : ℕ} (hij : i ≠ j) :
    |e i| ≤ dist (T (v i)) (T (v j)) := by
  have hh : ⟪v i,T (v i)-T (v j)⟫_ℂ = (e i:ℂ) := by
    rw [inner_sub_right,he,he,inner_smul_right,inner_smul_right,ho.inner_eq_zero hij,
      inner_self_eq_norm_sq_to_K,ho.norm_eq_one]
    simp
  have hn := norm_inner_le_norm (𝕜 := ℂ) (v i) (T (v i)-T (v j))
  rw [hh,Complex.norm_real,Real.norm_eq_abs,ho.norm_eq_one,one_mul] at hn
  rw [dist_eq_norm]
  exact hn

/-- Compactness forces the selected eigenvalues to vanish in any
enumeration. This argument uses neither positivity nor maximality. -/
theorem eigen_zero (hc : IsCompactOperator T) (ho : Orthonormal ℂ v)
    (he : ∀ i, T (v i) = (e i : ℂ) • v i) : Tendsto e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨τ,hτ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨K,hK,hs⟩ := hc.image_closedBall_subset_compact 1
  have hmem (i : ℕ) : T (v (τ i)) ∈ K :=
    hs ⟨v (τ i), by simp [Metric.mem_closedBall,ho.norm_eq_one],rfl⟩
  obtain ⟨_,_,σ,hσ,hlim⟩ := hK.tendsto_subseq hmem
  obtain ⟨n,hclose⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  apply hbad (σ n)
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (distance_lower ho he (hτ (hσ (Nat.lt_succ_self n))).ne).trans_lt
    (hclose n le_rfl (n+1) (Nat.le_succ n))

theorem complete (hc : IsCompactOperator T) (hi : Function.Injective T)
    (ho : Orthonormal ℂ v) (he : ∀ i, T (v i) = (e i : ℂ) • v i)
    (hb : ∀ n (x : UnitTorusL2), (∀ j < n, ⟪v j,x⟫_ℂ = 0) → ‖T x‖ ≤ e n*‖x‖) :
    (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hn
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have ht : 0 < ‖T x‖ := norm_pos_iff.mpr (fun h => hn (hi (h.trans T.map_zero.symm)))
  have hlo (n : ℕ) : ‖T x‖ / ‖x‖ ≤ e n := by
    rw [div_le_iff₀ hx']
    exact hb n x fun j _ => (Submodule.mem_orthogonal _ _).mp hx (v j)
      (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨n,hs⟩ := ((eigen_zero hc ho he).eventually (gt_mem_nhds (div_pos ht hx'))).exists
  exact not_lt_of_ge (hlo n) hs

def makeBasis (hc : IsCompactOperator T) (hi : Function.Injective T)
    (ho : Orthonormal ℂ v) (he : ∀ i, T (v i) = (e i : ℂ) • v i)
    (hb : ∀ n (x : UnitTorusL2), (∀ j < n, ⟪v j,x⟫_ℂ = 0) → ‖T x‖ ≤ e n*‖x‖) :
    HilbertBasis ℕ ℂ UnitTorusL2 :=
  HilbertBasis.mkOfOrthogonalEqBot ho (complete hc hi ho he hb)

@[simp] theorem makeBasis_apply (hc : IsCompactOperator T) (hi : Function.Injective T)
    (ho : Orthonormal ℂ v) (he : ∀ i, T (v i) = (e i : ℂ) • v i)
    (hb : ∀ n (x : UnitTorusL2), (∀ j < n, ⟪v j,x⟫_ℂ = 0) → ‖T x‖ ≤ e n*‖x‖)
    (n : ℕ) : makeBasis hc hi ho he hb n = v n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho (complete hc hi ho he hb)) n

end Critical.Modes
