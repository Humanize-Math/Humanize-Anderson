import Critical.AnnulusFreeCellsPrice
import Critical.AnnulusFreeReduction

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Finset Metric
open scoped ENNReal FixedMass InnerProductSpace
local instance whirlCutEstimatePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [m : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {x : UnitTorus} {N θ ε : ℝ} {v : View n N θ}


def recentre (μ : Measure Ω) (X : Ω → ℝ) (z : Ω) := X z - ∫ u, X u ∂μ

structure PairTest (r : Regions UnitTorus μ) (x : UnitTorus) (F G : Cell n → Ω → ℝ)
    (ε : ℝ) : Prop where
  left : ∀ i, MemLp (F i) 2 μ
  right : ∀ j, MemLp (G j) 2 μ
  decay : ∃ (κ : ℝ) (hκ : 0 < κ) (B R : ℝ),
    0 ≤ B ∧ B * decayPrice hκ + (n:ℝ)^4*R ≤ ε ∧
    ∀ i j, let X := recentre μ (F i)
           let U := shortProjection r (tile x i) (tile x j) X
           let V := shortProjection r (tile x j) (tile x i) (G j)
           rms μ (X-U)*rms μ (G j) + rms μ U*rms μ (G j-V) ≤
             B * Real.exp (-κ * separation x i j) + R

variable [IsProbabilityMeasure μ] {r : Regions UnitTorus μ}

omit [NeZero n] in
theorem PairTest.independent {F G : Cell n → Ω → ℝ} (h : PairTest r x F G ε)
    (hs : ∀ U, r.info U ≤ m) :
    DisjointPatches μ x (fun i => recentre μ (F i)) G ε := by
  have hm i : MemLp (recentre μ (F i)) 2 μ := (h.left i).sub (memLp_const _)
  obtain ⟨κ,hκ,B,R,hB,hR,ht⟩ := h.decay
  refine ⟨hm,h.right,κ,hκ,B,R,hB,hR,fun i j =>
    Factorized.project r hs (hm i) (h.right j) ?_ (ht i j)⟩
  unfold recentre
  rw [integral_sub ((h.left i).integrable (by norm_num)) (integrable_const _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self]

theorem PairTest.price {F G : Cell n → Ω → ℝ} (h : PairTest r x F G ε)
    (hs : ∀ U, r.info U ≤ m) (hm : ∫ z, total F z ∂μ = 0) :
    |∫ z, total F z * total G z ∂μ| ≤ ε := by
  have ha (z : Ω) : total (fun i => recentre μ (F i)) z = total F z := by
    unfold total at hm ⊢
    rw [integral_const_mul,integral_finset_sum _ (fun i _ =>
      (h.left i).integrable (by norm_num))] at hm
    simp only [recentre,sum_sub_distrib,mul_sub,hm,sub_zero]
  simpa only [ha] using (h.independent hs).bound

theorem PairTest.coefficient {F G : Ω → K} {Y : Cell n → Ω → ℝ} {X P : Ω → ℝ}
    (h : PairTest r x (fun i z => Y i z - v.raw x (F z) i)
      (fun j z => v.raw x (G z) j) ε)
    (hs : ∀ U, r.info U ≤ m)
    (hf : ∀ z, X z = View.constantEntry (F z))
    (hg : ∀ z, P z = View.constantEntry (G z))
    (hx : Integrable X μ ∧ ∫ z, X z ∂μ = 0)
    (hy : ∀ i, Integrable (Y i) μ ∧ ∫ z, Y i z ∂μ = 0) :
    |∫ z, (total Y z - X z)*P z ∂μ| ≤ ε := by
  have he (z : Ω) :
      total (fun i t => Y i t - v.raw x (F t) i) z = total Y z - X z := by
    rw [hf]
    simp only [total,sum_sub_distrib,mul_sub,v.raw_sum,View.constantEntry]
  have hi : Integrable (total Y) μ :=
    (integrable_finset_sum univ (fun i _ => (hy i).1)).const_mul _
  have hz : (∫ z, total Y z ∂μ) = 0 := by
    unfold total
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => (hy i).1)]
    simp only [fun i => (hy i).2,sum_const_zero,mul_zero]
  have hm : (∫ z, total (fun i t => Y i t - v.raw x (F t) i) z ∂μ) = 0 := by
    simp_rw [he]
    rw [integral_sub hi hx.1,hx.2,hz,sub_self]
  refine le_trans (le_of_eq ?_) (h.price hs hm)
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [he,hg]
  simp only [total,v.raw_sum,View.constantEntry]

end Critical.Tangent.FreeSum
