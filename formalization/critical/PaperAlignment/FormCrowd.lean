import Critical.AlarmPacking

/-! A counting bound for rare cells. The threshold may be chosen
separately at each fixed radius and spatial window. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {w A c N : ℝ} {a : Seed.Cover w}

def count (s : Finset (Fin a.n)) (Y : Fin a.n → Set Z) (z : Z) :=
  ((s.filter (fun i => z ∈ Y i)).card:ℝ)

theorem tail (hw : 0 < w) (hu : w ≤ 1) (ha : 0 ≤ A)
    (s : Finset (Fin a.n)) (Y D : Fin a.n → Set Z)
    (he : ∀ i, Y i ⊆ D i) (hp : ∀ i, μ.real (D i) ≤ Real.exp (-c*N))
    (k : ℕ) (hi : ∀ f : Fin k → s,
      Pairwise (fun i l => A*w < dist (a.center (f i)) (a.center (f l))) →
        iIndepSet (fun i => D (f i)) μ) :
    μ.real {z | (k:ℝ)*(2*(A+1)+1)^4 < count s Y z} ≤
      (s.card:ℝ)^k * Real.exp (-(c*k)*N) := by
  let S (h : Fin k → s) := {z |
    Pairwise (fun i l => A*w < dist (a.center (h i)) (a.center (h l))) ∧
      ∀ i, z ∈ Y (h i)}
  have hm : {z | (k:ℝ)*(2*(A+1)+1)^4 < count s Y z} ⊆ ⋃ h, S h := by
    intro z hz
    obtain ⟨f,hf,hd⟩ := pack hw hu ha a k (s.filter (fun i => z ∈ Y i)) hz
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨f i,(Finset.mem_filter.mp (hf i)).1⟩,
      hd,fun i => (Finset.mem_filter.mp (hf i)).2⟩
  refine (measureReal_mono hm).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hcard : (s.card:ℝ)^k * Real.exp (-(c*k)*N) =
      ∑ _h : Fin k → s, Real.exp (-c*N)^k := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      nsmul_eq_mul,Nat.cast_pow,← Real.exp_nat_mul]
    congr 2
    ring
  rw [hcard]
  apply Finset.sum_le_sum
  intro h _
  by_cases hd : Pairwise (fun i l => A*w < dist (a.center (h i)) (a.center (h l)))
  · have hin : S h ⊆ ⋂ i ∈ (Finset.univ : Finset (Fin k)), D (h i) := by
      intro z hz
      exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun _ => he _ (hz.2 i)
    refine (measureReal_mono hin).trans ?_
    have he := (hi h hd).meas_biInter Finset.univ
    rw [Measure.real,he,ENNReal.toReal_prod]
    refine le_trans (b := ∏ _i : Fin k, Real.exp (-c*N))
      (Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) ?_) (by simp)
    exact fun i _ => hp (h i)
  · have hs : S h = ∅ := Set.eq_empty_of_subset_empty (fun _ hz => (hd hz.1).elim)
    rw [hs,measureReal_empty]
    positivity

end Critical.Shield.Alarm.OffBall.Source.Rows