import Critical.SpatialFourthTriangle
import Critical.SpatialFourthZone

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthSolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthSolveProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {k J : ℕ} {D δ : ℝ} {a : ℕ → ℝ}
  {F Q U : ℕ → C(UnitTorus,ℝ)} {V : ℕ → ℕ → C(UnitTorus,ℝ)}

theorem gain_small {b c v x y : ℝ} (hy : 0 ≤ y)
    (h : y ≤ b*(x+v*(c+δ*y))) (hs : b*v*δ ≤ 1/2) :
    y ≤ 2*b*(x+v*c) := by
  linarith only [h,mul_le_mul_of_nonneg_right hs hy]

/-- Sparse active chains allow the long-range links to be absorbed
after a fixed number of iterations, independently of the depth k. -/
theorem solve (Z : ℕ → ℕ → Set UnitTorus) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ j < k, 0 < a j) (he : ∀ j < k, Z 0 j = ∅)
    (hl : ∀ j < k, Z (J+1) j = Set.univ)
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : ∀ j < k, energy (U j) / a j ≤ B)
    (hv : ∀ (n j : ℕ), j < k → ∀ i < j,
      restricted (Z (n+1) j) (V i j) / a j ≤
        D * (restricted (Z n i) (Q i) / a i) + (C + δ*(energy (Q i) / a i)))
    (hs : (1+k*D)^(J+1)*k*δ ≤ 1/2) :
    ∀ j < k, energy (Q j) / a j ≤ 2*(1+k*D)^(J+1)*(B+k*C) := by
  intro j hj
  let Y (l : ℕ) := energy (Q l)/a l
  obtain ⟨l,hl',hy⟩ := Finset.exists_max_image (Finset.range k) Y
    ⟨j,Finset.mem_range.mpr hj⟩
  have hk := Finset.mem_range.mp hl'
  have hn : 0 ≤ Y l := div_nonneg (energy_nn _) (ht _ hk).le
  refine (hy j (Finset.mem_range.mpr hj)).trans (gain_small hn ?_ hs)
  have hc : 0 ≤ C + δ*Y l := by positivity
  have hh := layers Z hD hB hc ht he hf hu (fun n t h i hi =>
    (hv n t h i hi).trans (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hy i (Finset.mem_range.mpr (hi.trans h))) hδ)))) (J+1) l hk
  rw [hl _ hk,restricted_all] at hh
  exact hh

end Gate
end Critical.Shield.Spatial
