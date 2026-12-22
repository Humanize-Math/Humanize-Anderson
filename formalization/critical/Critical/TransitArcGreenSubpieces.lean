import Critical.TransitArcGreenSubmeasure
import Critical.TransitArcGreenPieces
noncomputable section
namespace Critical.Tangent.Even
open PAM4D FixedMass MeasureTheory Filter Set Critical.Shield.Alarm.OffBall
open scoped ENNReal FixedMass
set_option maxHeartbeats 260000
local instance greenPieceSubFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b r κ A H C : ℝ} {μ : Measure (ℕ → Ω)}
  {V : Type*} [NormedAddCommGroup V] {Y : (ℕ → Ω) → V}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {ν : Measure (ℕ → Ω)} {X : (ℕ → Ω) → ℝ} {p : ℕ}

theorem Pieces.submeasure (h : Pieces W ρ p X a b r) (hp : 2 ≤ p) (hm : Measurable X)
    (hν : ν ≤ ν₀)
    (h₀ : ∀ u D, MeasurableSet[(rawInfo W (Metric.closedBall u ρ)).space] D →
      ν.real D ≤ Real.exp (-κ*A)*(ν₀).real D + Real.exp (-H*A)) :
    Bound ν p X (fee p A κ H a b + r) := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  obtain ⟨Λ,m,π,F,R,hF,hy,hl,h₁,h₂,hr,he⟩ := h
  letI : MeasurableSpace Λ := m
  let G (q : (ℕ → Ω) × Λ) := F q.2 q.1
  have hg : Measurable G := hF.comp measurable_swap
  have he' (t : Λ) : Bound ν p (fun z => G (z,t)) (fee p A κ H a b) := by
    obtain ⟨u,hu⟩ := hl t
    have hu' : Measurable[(rawInfo W (Metric.closedBall u ρ)).space] (fun z => ‖F t z‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hy _ _)] using hu
    exact Bound.localized_submeasure (rawInfo W _).le hν hp (h₁ t) (h₂ t) hu' (h₀ u)
  have hn : p ≠ 0 := by omega
  have ht : Nonempty Λ := by
    by_contra ht
    have hu : (Set.univ : Set Λ) = ∅ := Set.Subset.antisymm
      (fun t _ => (ht ⟨t⟩).elim) (Set.empty_subset _)
    exact one_ne_zero ((measure_univ (μ := (π : Measure Λ))).symm.trans (by rw [hu,measure_empty]))
  obtain ⟨t⟩ := ht
  have hm' := (Bound.sections (ρ:=(π : Measure Λ)) hn (he' t).pos
    hg.aestronglyMeasurable he').avg hn
  refine (hm'.add (hr.mono_measure hν).norm hn).major hm.aestronglyMeasurable ?_
  filter_upwards [ae_mono hν he] with z hz
  exact (hz.trans (add_le_add le_rfl (le_abs_self (R z)))).trans (le_abs_self _)

theorem GreenPieces.submeasure (h : GreenPieces W μ ρ Y a b r) (hm : μ ≤ ν₀) (hν : ν ≤ μ)
    (h₀ : ∀ u D, MeasurableSet[(rawInfo W (Metric.closedBall u ρ)).space] D →
      ν.real D ≤ Real.exp (-κ*A)*(ν₀).real D + Real.exp (-H*A))
    (hc : fee 128 A κ H a b + r ≤ C) :
    Capped ν 128 Y C := by
  obtain ⟨F,hF,hp,hY⟩ := h
  have hf := (hp.submeasure (by decide) hF (hν.trans hm) h₀).mono hc
  exact hf.capped.major (ae_mono hν hY)

end Critical.Tangent.Even
