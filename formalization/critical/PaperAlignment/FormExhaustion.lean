import PaperAlignment.FormSlots

/-! Simultaneous limits of all cell suprema on a compact exhaustion.
The limiting square sum is the actual limit of the finite energies. -/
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




abbrev Label := Σ d : ℕ, Σ m : ℕ, Fin (slots d m)

theorem diagonal {I : Type} [Countable I] (B : I → ℝ)
    (hB : ∀ i, 0 ≤ B i) (X : ℕ → I → ℝ) (hn : ∀ n i, 0 ≤ X n i)
    (hx : ∀ i, ∀ᶠ n in atTop, X n i ≤ B i) :
    ∃ (ρ : ℕ → ℕ) (Y : I → ℝ), StrictMono ρ ∧
      ∀ i, Tendsto (fun n => X (ρ n) i) atTop (𝓝 (Y i)) := by
  let G := ∀ i : I, ↥(Set.Icc (0:ℝ) (B i))
  let Z (n : ℕ) : G := fun i =>
    ⟨min (X n i) (B i),le_min (hn n i) (hB i),min_le_right _ _⟩
  obtain ⟨y,_,ρ,hρ,ht⟩ := (isCompact_univ (X := G)).tendsto_subseq (fun n => mem_univ (Z n))
  refine ⟨ρ,fun i => (y i).val,hρ,fun i => ?_⟩
  have hh := (continuous_apply i).continuousAt.tendsto.comp ht
  refine (continuous_subtype_val.continuousAt.tendsto.comp hh).congr' ?_
  filter_upwards [hρ.tendsto_atTop.eventually (hx i)] with n h
  exact min_eq_left h

def growth (K : ℝ) (d m : ℕ) := K*(1+(d:ℝ)+Real.log (2+((m:ℝ)+1)))^5

structure Exhaustion (v : ℕ → Visit (supply P) scope) (hσ : 0 < σ) (ω : ℕ → Space Ω) where
  ρ : ℕ → ℕ
  mono : StrictMono ρ
  X : ∀ d m : ℕ, Fin (slots d m) → ℝ
  vals : ∀ d m i, Tendsto (fun n => row (v (ρ n)) hσ (ω (ρ n)) d m i) atTop
    (𝓝 (X d m i))
  energy_limit : ∀ d m : ℕ, Tendsto (fun n => energy (v (ρ n)) hσ d (m+1) (ω (ρ n))) atTop
    (𝓝 (∑ i, X d m i ^ 2))
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ d m, ∑ i, X d m i ^ 2 ≤ growth K d m

theorem CompactEnergy.exhaustion (h : CompactEnergy v hσ ω) :
    Nonempty (Exhaustion v hσ ω) := by
  obtain ⟨K,hK,hh⟩ := h
  let B (i : Label) := growth K i.1 i.2.1
  let X (n : ℕ) (i : Label) := row (v n) hσ (ω n) i.1 i.2.1 i.2.2
  have hB (i : Label) : 0 ≤ B i := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+((i.2.1:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) i.2.1])
    unfold B growth
    positivity
  have hs (i : Label) : ∀ᶠ n in atTop, X n i ^ 2 ≤ B i := by
    obtain ⟨d,m,i⟩ := i
    filter_upwards [hh d ((m:ℝ)+1) (by simp)] with n hn
    rw [← row_sq] at hn
    exact (Finset.single_le_sum (f := fun i => row (v n) hσ (ω n) d m i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hn
  obtain ⟨ρ,Y,hρ,hy⟩ := diagonal B hB (fun n i => X n i ^ 2)
    (fun _ _ => sq_nonneg _) hs
  let Z (d m : ℕ) (i : Fin (slots d m)) := Real.sqrt (Y ⟨d,m,i⟩)
  have hz (d m : ℕ) (i : Fin (slots d m)) :
      Tendsto (fun n => row (v (ρ n)) hσ (ω (ρ n)) d m i) atTop (𝓝 (Z d m i)) := by
    simpa only [X,Real.sqrt_sq (row_nonneg _ _ _ _ _ _)] using (hy ⟨d,m,i⟩).sqrt
  have he (d m : ℕ) : Tendsto (fun n => energy (v (ρ n)) hσ d (m+1) (ω (ρ n))) atTop
      (𝓝 (∑ i, Z d m i ^ 2)) := by
    simpa only [row_sq] using tendsto_finset_sum Finset.univ (fun i _ => (hz d m i).pow 2)
  exact ⟨⟨ρ,hρ,Z,hz,he,K,hK,fun d m =>
    le_of_tendsto (he d m) (hρ.tendsto_atTop.eventually (hh d ((m:ℝ)+1) (by simp)))⟩⟩

end Critical.Shield.Alarm.OffBall.Source.Rows