import PaperAlignment.FormLastSeries

/-! One subsequence for all local heat readings at the observation scale. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestDiagFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace FinalRow

open Classical OffBall.Source.Rows

open RealAxis.HeatSymbol
variable {σ D A c : ℝ} {hσ : 0 < σ}
variable {g : Frame Ω m} {x : ℕ → ℝ}

variable {ρ : ℕ → ℕ} {u : ℕ → ℕ → Ω}

abbrev Column := Σ l : ℕ, Fin (slots 0 l)

def Limits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (hx : Along f x) (hσ : 0 < σ)
    (ρ : ℕ → ℕ) (u : ℕ → ℕ → Ω) :=
  ∃ (Y : ∀ l : ℕ, Fin (slots 0 l) → ℝ) (K : ℝ), 0 ≤ K ∧
  ∀ l : ℕ,
    (∀ i, Tendsto (fun n => row (f (ρ n)) (x (ρ n)) (unit (g := f (ρ n)) (hx (ρ n)))
      hσ (restore W (u n)) l i) atTop (𝓝 (Y l i))) ∧
    Tendsto (fun n => energy (f (ρ n)) (x (ρ n)) hσ (l+1) (restore W (u n)))
      atTop (𝓝 (∑ i, Y l i^2)) ∧ ∑ i, Y l i^2 ≤ Rows.growth K 0 l

theorem limits (hx : Along f x) (h : CompactEnergy W f x hσ E) (hρ : StrictMono ρ)
    (hu : ∀ n, u n ∈ E (ρ n)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ Limits W f x hx hσ (ρ ∘ τ) (u ∘ τ) := by
  obtain ⟨K,hK,hh⟩ := h
  let B (i : Column) := Rows.growth K 0 i.1
  let Z (n : ℕ) (i : Column) := row (f (ρ n)) (x (ρ n)) (unit (g := f (ρ n)) (hx (ρ n)))
    hσ (restore W (u n)) i.1 i.2
  have hB (i : Column) : 0 ≤ B i := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+((i.1:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) i.1])
    unfold B Rows.growth
    positivity
  have hbound (l : ℕ) : ∀ᶠ n in atTop,
      energy (f (ρ n)) (x (ρ n)) hσ (l+1) (restore W (u n)) ≤ Rows.growth K 0 l := by
    filter_upwards [hρ.tendsto_atTop.eventually (hh (l+1) (by simp))] with n hn
    simpa only [Rows.growth,Nat.cast_zero,add_zero] using hn _ (hu n)
  have hs (i : Column) : ∀ᶠ n in atTop, Z n i ^ 2 ≤ B i := by
    obtain ⟨l,i⟩ := i
    filter_upwards [hbound l] with n hn
    have he := row_sq (f (ρ n)) (x (ρ n)) (unit (g := f (ρ n)) (hx (ρ n)))
      hσ (restore W (u n)) l
    exact (Finset.single_le_sum (f := fun i => Z n ⟨l,i⟩ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (he.le.trans hn)
  obtain ⟨τ,Y,hτ,hy⟩ := Rows.diagonal B hB (fun n i => Z n i ^ 2)
    (fun _ _ => sq_nonneg _) hs
  let X (l : ℕ) (i : Fin (slots 0 l)) := Real.sqrt (Y ⟨l,i⟩)
  refine ⟨τ,hτ,X,K,hK,?_⟩
  intro l
  have hz (i : Fin (slots 0 l)) :
      Tendsto (fun n => Z (τ n) ⟨l,i⟩) atTop (𝓝 (X l i)) := by
    have h₀ (n) : 0 ≤ Z n ⟨l,i⟩ := row_nonneg _ _ _ _ _ _ _
    simpa only [Real.sqrt_sq (h₀ _)] using (hy ⟨l,i⟩).sqrt
  have he : Tendsto (fun n => energy (f (ρ (τ n))) (x (ρ (τ n))) hσ (l+1)
      (restore W (u (τ n)))) atTop (𝓝 (∑ i, X l i ^ 2)) := by
    simpa only [Z,row_sq] using tendsto_finset_sum Finset.univ (fun i _ => (hz i).pow 2)
  exact ⟨hz,he,le_of_tendsto he (hτ.tendsto_atTop.eventually (hbound l))⟩

end FinalRow
end Critical.Shield.Alarm.Selection
