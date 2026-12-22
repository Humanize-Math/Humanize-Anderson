import Critical.AnnulusBallPieces
import Critical.AnnulusEvenCap
noncomputable section
namespace Critical.Tangent.Even
open PAM4D FixedMass MeasureTheory Filter Set Critical.Shield.Alarm.OffBall
open scoped ENNReal FixedMass
set_option maxHeartbeats 260000
local instance greenPieceOneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b r κ A H C : ℝ} {μ : Measure (ℕ → Ω)}
  {V : Type*} [NormedAddCommGroup V] {Y : (ℕ → Ω) → V}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def GreenPieces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (μ : Measure (ℕ → Ω)) (ρ : ℝ) (Y : (ℕ → Ω) → V) (a b r : ℝ) : Prop :=
  ∃ F : (ℕ → Ω) → ℝ, Measurable F ∧ Pieces W ρ 128 F a b r ∧ ∀ᵐ z ∂μ, ‖Y z‖ ≤ ‖F z‖

theorem GreenPieces.restrict (h : GreenPieces W μ ρ Y a b r) (hm : μ ≤ ν₀)
    {S : Set (ℕ → Ω)} (hs : MeasurableSet S)
    (h₀ : ∀ u D, MeasurableSet[(rawInfo W (Metric.closedBall u ρ)).space] D →
      (ν₀).real (S ∩ D) ≤ Real.exp (-κ*A)*(ν₀).real D + Real.exp (-H*A))
    (hc : fee 128 A κ H a b + r ≤ C) :
    Capped (μ.restrict S) 128 Y C := by
  obtain ⟨F,hF,hp,hY⟩ := h
  have hf := (hp.restrict (by decide) hF hs h₀).mono hc
  refine ((hf.mono_measure (Measure.restrict_le_self.trans hm)).capped).major ?_
  filter_upwards [ae_restrict_of_ae hY,ae_restrict_mem hs] with z hz hz'
  rw [Set.indicator_of_mem hz']
  exact hz

end Critical.Tangent.Even
