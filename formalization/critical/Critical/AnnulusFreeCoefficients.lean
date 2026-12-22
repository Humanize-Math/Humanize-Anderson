import Critical.AnnulusFreeKernel

/-! Quadratic energy of the two coefficient matrices of the localized
Gaussian integration by parts. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {n L : ℕ} [NeZero n] (hm : 4*L ≤ n)

omit [NeZero n] in
theorem weight_left (hl : 0 < L) (f : Cell n → ℝ) :
    (∑ i, ∑ j, (f i * p hm i j)^2) = (∑ i, f i^2) / size L ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow,p_square,← Finset.mul_sum,p_row hm hl,mul_one,div_eq_mul_inv]

theorem weight_right (hl : 0 < L) (f : Cell n → ℝ) :
    (∑ i, ∑ j, (f j * p hm i j)^2) = (∑ i, f i^2) / size L ^ 2 := by
  rw [Finset.sum_comm,← weight_left hm hl]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [p_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (r : Regions UnitTorus μ) {b : ℕ}
  {F G : Cell n → Ω → ℝ} {w B C D : ℝ}

def pairCoeff (hm : 4*L ≤ n) (f : Cell n → ℝ) (left : Bool) (i j : Cell n) :=
  f (if left then i else j) * p hm i j

theorem Regions.pair_coeff (hl : 0 < L) (hw : 0 < w) (hu : w ≤ 1) (hb : 2*w ≤ (b:ℝ)/n)
    (hf : Centered μ F B) (hg : Centered μ G C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ D)
    (f : Cell n → ℝ) (x : UnitTorus)
    (hF : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i))
    (hG : ∀ j, Measurable[r.info (closedBall (tile x j) w)] (G j))
    (ha : (∑ i, f i ^ 2) ≤ D ^ 2)
    (he : ∀ (i : Cell n) d, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) d))
    (left : Bool) :
    eLpNorm (array Finset.univ Finset.univ (pairCoeff hm f left) F G) 128 μ ≤ ENNReal.ofReal
      (colours b*((colours b*(254*B*C*tileCost))*(D/size L))) := by
  have hs := size_pos hl
  refine r.mesh_pairs (Nat.pos_of_ne_zero (NeZero.ne _)) hw hu hb hf hg hB hC
    (div_nonneg hd hs.le) _ x hF hG ?_ ?_
  · rw [div_pow]
    refine le_trans ?_ (div_le_div_of_nonneg_right ha (sq_nonneg _))
    cases left
    · exact (weight_right hm hl f).le
    · exact (weight_left hm hl f).le
  intro i j h
  have hn : j ∈ neighbors hm i := by
    apply of_not_not
    intro hx
    apply h
    simp [pairCoeff,p,hx]
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hn
  rw [tile_offset]
  exact he i d

end Critical.Tangent.FreeSum
