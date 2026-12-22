import Critical.JointCount
import Critical.JointCloudCost
import Critical.JointRates

/-! Uniform same-radius counts including the final scheduled layer.
Prove the estimate directly on a cover, so no successor visit is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ H : ℝ} {s : Setup β}
open Classical
namespace Cloud
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {w U a D : ℝ} (p : Seed.Cover w)
  (Y F : Fin p.n → Set Z)

theorem single_price (hw : 0 < w) (hu : w ≤ 1) (hU : 0 ≤ U)
    (ha : 0 ≤ a) (hs : ∀ i, Y i ⊆ F i)
    (hf : ∀ i, μ.real (F i) ≤ a) (k : ℕ)
    (hi : ∀ t : Fin k → Fin p.n,
      Pairwise (fun i j => U*w < dist (p.center (t i)) (p.center (t j))) →
      iIndepSet (fun i => F (t i)) μ)
    (I : Finset (Fin p.n)) :
    μ.real {z | (k:ℝ)*(2*(U+1)+1)^4 < ((I.filter (fun i => z ∈ Y i)).card:ℝ)} ≤
      (I.card:ℝ)^k * a^k := by
  let S (h : Fin k → I) := {z |
    Pairwise (fun i l => U*w < dist (p.center (h i)) (p.center (h l))) ∧
    ∀ i, z ∈ Y (h i)}
  have sub : {z | (k:ℝ)*(2*(U+1)+1)^4 < ((I.filter (fun i => z ∈ Y i)).card:ℝ)} ⊆ ⋃ h, S h := by
    intro z hz
    obtain ⟨f,hf,he⟩ := pack hw hu hU p k _ hz
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨f i,(Finset.mem_filter.mp (hf i)).1⟩,he,
      fun i => (Finset.mem_filter.mp (hf i)).2⟩
  have cost (h : Fin k → I) : μ.real (S h) ≤ a^k := by
    by_cases hp : Pairwise (fun i l => U*w < dist (p.center (h i)) (p.center (h l)))
    · have hin : S h ⊆ ⋂ i ∈ (Finset.univ : Finset (Fin k)), F (h i) := by
        intro z hz
        exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun _ => hs _ (hz.2 i)
      refine (measureReal_mono hin).trans ?_
      have he := (hi (fun i => (h i).val) hp).meas_biInter Finset.univ
      rw [Measure.real,he,ENNReal.toReal_prod]
      exact (Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
        (fun i _ => hf (h i))).trans_eq (by simp)
    · have hh : S h = ∅ := Set.eq_empty_of_subset_empty (fun _ hz => (hp hz.1).elim)
      rw [hh,measureReal_empty]
      positivity
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun h _ => cost h)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow]

theorem local_price (hw : 0 < w) (hu : w ≤ 1) (hU : 0 ≤ U)
    (ha : 0 ≤ a) (hs : ∀ i, Y i ⊆ F i)
    (hf : ∀ i, μ.real (F i) ≤ a) (k : ℕ)
    (hi : ∀ t : Fin k → Fin p.n,
      Pairwise (fun i j => U*w < dist (p.center (t i)) (p.center (t j))) →
      iIndepSet (fun i => F (t i)) μ) (hd : 1 ≤ D) :
    μ.real {z | ¬ p.localCount (fun i => z ∈ Y i) D ((k:ℝ)*(2*(U+1)+1)^4)} ≤
      (p.n:ℝ)*(((5*D)^4)^k*a^k) := by
  let I (u : Fin p.n) := Finset.univ.filter (fun i => p.center u ∈
    Metric.ball (p.center i) ((2*D)*w))
  let event (u : Fin p.n) := {z | (k:ℝ)*(2*(U+1)+1)^4 <
    (((I u).filter (fun i => z ∈ Y i)).card:ℝ)}
  have sub : {z | ¬ p.localCount (fun i => z ∈ Y i) D ((k:ℝ)*(2*(U+1)+1)^4)} ⊆
      ⋃ u, event u := by
    intro z hz
    refine Classical.byContradiction fun he => hz ?_
    intro x
    let u := p.label x
    have hh : (((I u).filter (fun i => z ∈ Y i)).card:ℝ) ≤ (k:ℝ)*(2*(U+1)+1)^4 :=
      not_lt.mp fun h => he (Set.mem_iUnion.mpr ⟨u,h⟩)
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hh
    intro i hi
    obtain ⟨hi',hy⟩ := (p.litNear_iff _ _ _ _).mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩,hy⟩
    have hn := p.near x
    rw [dist_comm] at hn
    exact (dist_triangle _ x _).trans_lt ((add_lt_add_of_le_of_lt hn hi').trans_le
      (by linarith only [mul_le_mul_of_nonneg_right hd hw.le]))
  have cost (u) : μ.real (event u) ≤ ((5*D)^4)^k*a^k := by
    have hD := zero_lt_one.trans_le hd
    have he := p.overlap hw hu (show 0 < 2*D by positivity) (p.center u)
    simp only [Set.indicator,Finset.sum_boole] at he
    have h₀ : ((I u).card:ℝ) ≤ (5*D)^4 := he.trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hd]) 4)
    exact (single_price p Y F hw hu hU ha hs hf k hi (I u)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ _) (by positivity))
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun u _ => cost u)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Cloud
end Critical.Shield.Method
