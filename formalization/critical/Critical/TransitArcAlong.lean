import Critical.TransitArcLowRate
import Critical.StripLocalReading
import Critical.FastBandCosine

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D Trajectory
open TwoLoop.Return.Difference
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N C D E ε : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V W : Grid 4 → Ω → ℝ} {F : Y → Grid 4 → Ω → ℝ} {x v : Y}


variable {f : ℝ → Y} {a b : ℝ}

theorem LowChange.cosine_dist (h : LowChange μ N V W ε) (i j : Fin 4) :
    dist (2*cosine (mean μ V) i j) (2*cosine (mean μ W) i j) ≤ ε := by
  rw [Real.dist_eq,← mul_sub,← cosine_difference,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (h.kinetic i j) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem low_along (hn : 0 < N) (hab : a ≤ b)
    (hf : ∀ t u : ℝ, f u = f t + (u-t) • v)
    (hc : ∀ t ∈ Icc a b, ContinuousAt (fun z => raw μ N 0 (F (f z))) t)
    (hm : ∀ t ∈ Icc a b, ∀ k, ContinuousAt (fun z => mean μ (F (f z)) k) t)
    (hr : ∀ t ∈ Ioo a b, LowRate μ N F (f t) v ε)
    (he : (b-a)*ε ≤ E) : LowChange μ N (F (f b)) (F (f a)) E := by
  have hh (G : (Grid 4 → Ω → ℝ) → ℝ)
      (hg : ∀ z ∈ Icc a b, ContinuousAt (fun t => G (F (f t))) z)
      (hd : ∀ {U U' : Grid 4 → Ω → ℝ} {D}, LowChange μ N U U' D → dist (G U) (G U') ≤ D) :
      dist (G (F (f b))) (G (F (f a))) ≤ E := by
    refine (right_dist hab hg ?_).trans he
    intro t ht r hr'
    have h₀ : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [id_eq,sub_self] using (continuousWithinAt_id (s:=Ioi t) (x:=t)).tendsto.sub_const t
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu))
    filter_upwards [h₀.eventually (hr t ht r hr')] with u hu
    rw [hf t u]
    exact hd hu
  constructor
  · have hs := hh (fun U => N*variance (U 0) μ)
      (fun z hz => (hc z hz).fst) (fun {_ _ _} h => by
        rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hn]; exact h.variance)
    rwa [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hn] at hs
  intro i j
  have hs := hh (fun U => 2*cosine (mean μ U) i j)
    (fun z hz => continuousAt_const.mul (((hm z hz 0).sub
      (((hm z hz (TwoLoop.Return.Difference.direction i j)).add (hm z hz (-TwoLoop.Return.Difference.direction i j))).div_const 2)).div_const unit))
    (fun {_ _ _} h => h.cosine_dist i j)
  rw [Real.dist_eq,← mul_sub,← cosine_difference,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr hs

end Critical.LinearFlow.Meter
