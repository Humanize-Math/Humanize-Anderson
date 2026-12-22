import Critical.AnnulusEvenSections
import Critical.AnnulusBallRaw
import Critical.AnnulusBallMoment
import Critical.RareBall

/-! A scalar probability price for local events implies a strong
norm estimate for arbitrary Banach-valued variables local to that ball. -/
noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance ballPiecesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- A common probability index is obtained by absorbing masses into the
integrand. The centre of the revealed ball may vary with each index. -/
def Pieces {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ : ℝ) (p : ℕ) (X : (ℕ → Ω) → ℝ) (a b r : ℝ) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (π : ProbabilityMeasure Λ)
    (Y : Λ → (ℕ → Ω) → ℝ) (R : (ℕ → Ω) → ℝ),
    Measurable (Function.uncurry Y) ∧ (∀ t z, 0 ≤ Y t z) ∧
    (∀ t, ∃ u, Measurable[(rawInfo W (Metric.closedBall u ρ)).space] (Y t)) ∧
    (∀ t, Bound (Seed.product P : Measure (ℕ → Ω)) p (Y t) a) ∧
    (∀ t, Bound (Seed.product P : Measure (ℕ → Ω)) (2*p) (Y t) b) ∧
    Bound (Seed.product P : Measure (ℕ → Ω)) p R r ∧
    ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)), ‖X z‖ ≤ (∫ t, Y t z ∂(π : Measure Λ)) + R z

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r κ A H : ℝ} {X : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def fee (p : ℕ) (A κ H a b : ℝ) :=
  (2*Real.exp (-κ*A))^(1/(p:ℝ))*a + (Real.exp (-H*A)/Real.exp (-κ*A))^(1/(2*(p:ℝ)))*b

theorem Pieces.restrict (h : Pieces W ρ p X a b r) (hp : 2 ≤ p) (hm : Measurable X)
    {S : Set (ℕ → Ω)} (hs : MeasurableSet S)
    (h₀ : ∀ u D, MeasurableSet[(rawInfo W (Metric.closedBall u ρ)).space] D →
      (ν₀).real (S ∩ D) ≤ Real.exp (-κ*A)*(ν₀).real D + Real.exp (-H*A)) :
    Bound ν₀ p (S.indicator X) (fee p A κ H a b + r) := by
  obtain ⟨Λ,m,π,Y,R,hY,hy,hl,h₁,h₂,hr,he⟩ := h
  letI : MeasurableSpace Λ := m
  let G (q : (ℕ → Ω) × Λ) := S.indicator (Y q.2) q.1
  have hg : Measurable G := by
    have hu : G = (Prod.fst ⁻¹' S : Set ((ℕ → Ω) × Λ)).indicator
        (fun q => Y q.2 q.1) := by
      funext q
      by_cases h : q.1 ∈ S <;> simp [G,h]
    rw [hu]
    exact (hY.comp measurable_swap).indicator (hs.preimage measurable_fst)
  have he' (t : Λ) : Bound ν₀ p (fun z => G (z,t)) (fee p A κ H a b) := by
    obtain ⟨u,hu⟩ := hl t
    have hu' : Measurable[(rawInfo W (Metric.closedBall u ρ)).space] (fun z => ‖Y t z‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hy _ _)] using hu
    exact Bound.localized (rawInfo W _).le hs hp (h₁ t) (h₂ t) hu' (h₀ u)
  have hn : p ≠ 0 := by omega
  have ht : Nonempty Λ := by
    by_contra ht
    have hu : (Set.univ : Set Λ) = ∅ := Set.Subset.antisymm
      (fun t _ => (ht ⟨t⟩).elim) (Set.empty_subset _)
    exact one_ne_zero ((measure_univ (μ := (π : Measure Λ))).symm.trans (by rw [hu,measure_empty]))
  obtain ⟨t⟩ := ht
  have hm' := (Bound.sections (ρ:=(π : Measure Λ)) hn (he' t).pos
    hg.aestronglyMeasurable he').avg hn
  refine (hm'.add hr.norm hn).major (hm.indicator hs).aestronglyMeasurable ?_
  filter_upwards [he] with z hz
  by_cases hx : z ∈ S
  · simp only [G,Set.indicator_of_mem hx]
    exact (hz.trans (add_le_add le_rfl (le_abs_self (R z)))).trans (le_abs_self _)
  · rw [indicator_of_not_mem hx,norm_zero]
    exact norm_nonneg _

end Critical.Tangent.Even
