import Critical.SpatialFourthRestricted

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthTriangleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthTriangleProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {k J : ℕ} {D q₀ : ℝ} {a : ℕ → ℝ}
  {F Q U : ℕ → C(UnitTorus,ℝ)} {V : ℕ → ℕ → C(UnitTorus,ℝ)}

theorem recursive_bound {j : ℕ} {Z : Set UnitTorus}
    (ht : 0 < a j) (hf : Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : energy (U j) / a j ≤ B)
    (hv : ∀ i < j, restricted Z (V i j) / a j ≤ C) :
    restricted Z (Q j) / a j ≤ B + j*C := by
  rw [hf]
  refine (div_le_div_of_nonneg_right ((restricted_add _ _ _).trans
    (add_le_add (restricted_le _ _) (restricted_sum _ _ _))) ht.le).trans ?_
  rw [add_div,Finset.sum_div]
  refine add_le_add hu ((Finset.sum_le_sum
    (fun i hi => hv i (Finset.mem_range.mp hi))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem grow {j : ℕ} (hj : j ≤ k) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (n : ℕ) :
    B + j*(D*((1+k*D)^n*(B+k*C))+C) ≤ (1+k*D)^(n+1)*(B+k*C) := by
  have he : B+k*C ≤ (1+k*D)^n*(B+k*C) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hh : (j:ℝ) ≤ k := by exact_mod_cast hj
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ D*((1+k*D)^n*(B+k*C))+C))).trans ?_
  rw [pow_succ]
  linarith only [he]

/-- Iteration after localizing the j-th output to its n-th layer.
The global remainder of each incoming link is bounded by C. -/
theorem layers (Z : ℕ → ℕ → Set UnitTorus) (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ j < k, 0 < a j) (he : ∀ j < k, Z 0 j = ∅)
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : ∀ j < k, energy (U j) / a j ≤ B)
    (hv : ∀ (n j : ℕ), j < k → ∀ i < j,
      restricted (Z (n+1) j) (V i j) / a j ≤
        D * (restricted (Z n i) (Q i) / a i) + C) :
    ∀ n j : ℕ, j < k → restricted (Z n j) (Q j) / a j ≤ (1+k*D)^n*(B+k*C) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [he j hj,restricted_zero,zero_div]
    positivity
  | succ n ih =>
    intro j hj
    refine le_trans ?_ (grow hj.le hD hB hC n)
    exact recursive_bound (ht j hj) (hf j hj) (hu j hj)
      (fun i hi => (hv n j hj i hi).trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih i (hi.trans hj)) hD) le_rfl))

end Gate
end Critical.Shield.Spatial
