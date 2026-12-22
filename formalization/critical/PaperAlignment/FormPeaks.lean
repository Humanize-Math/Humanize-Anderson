import PaperAlignment.FormCompact

/-! Any limiting family of distinct cells in a fixed ball inherits
the same square bound. Cell labels may vary with the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}
variable {v : ℕ → Visit (supply P) scope} {hσ : 0 < σ} {ω : ℕ → Space Ω} {M : ℝ}


variable {ι : Type} {d : ℕ} {r : ℕ → ℕ} {j : ∀ n : ℕ, ι → Fin (grid (v (r n)) d).n}
    {X : ι → ℝ}

def Limits (v : ℕ → Visit (supply P) scope) (hσ : 0 < σ) (ω : ℕ → Space Ω)
    (d : ℕ) (M : ℝ) (r : ℕ → ℕ) (j : ∀ n : ℕ, ι → Fin (grid (v (r n)) d).n)
    (X : ι → ℝ) : Prop :=
  (∀ s : Finset ι, ∀ᶠ n in atTop, Set.InjOn (j n) ↑s ∧
    ∀ i ∈ s, j n i ∈ inBall (v (r n)) d M) ∧
  ∀ i, Tendsto (fun n => peak (v (r n)) d hσ (j n i) (ω (r n))) atTop (𝓝 (X i))

theorem CompactEnergy.limit (h : CompactEnergy v hσ ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (M : ℝ), 1 ≤ M → ∀ (r : ℕ → ℕ), StrictMono r →
      ∀ {ι : Type} (j : ∀ n : ℕ, ι → Fin (grid (v (r n)) d).n) (X : ι → ℝ),
      Limits v hσ ω d M r j X →
      Summable (fun i => (X i)^2) ∧ ∑' i, (X i)^2 ≤ K*(1+(d:ℝ)+Real.log (2+M))^5 := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  intro d M hM r hr ι j X h
  have hb (s : Finset ι) : ∑ i ∈ s, X i ^ 2 ≤ K*(1+(d:ℝ)+Real.log (2+M))^5 := by
    refine le_of_tendsto (tendsto_finset_sum s (fun i _ => (h.2 i).pow 2)) ?_
    filter_upwards [hr.tendsto_atTop.eventually (hh d M hM),h.1 s] with n hn ht
    apply le_trans _ hn
    unfold energy
    rw [← Finset.sum_image (f := fun i => peak (v (r n)) d hσ i (ω (r n))^2) ht.1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    exact Finset.image_subset_iff.mpr ht.2
  have hs := summable_of_sum_le (fun i => sq_nonneg (X i)) hb
  exact ⟨hs,le_of_tendsto hs.hasSum (.of_forall hb)⟩

end Critical.Shield.Alarm.OffBall.Source.Rows