import PaperAlignment.MajPaper

/-! The rare-event estimate directly for the Hilbert-valued indicator in Lᵖ. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

open Critical.Tangent.Cylindrical Critical.Tangent.Turn
open scoped ScoreNoise ContinuousMap


variable {H : Type*} [NormedAddCommGroup H] {X : (ℕ → Ω) → H}


theorem Costs.memLp (hp : 2 ≤ p) (hρ : 0 < ρ) (h : Costs W π ρ p X a b r)
    (hx : AEStronglyMeasurable X ν) : MemLp X (ENNReal.ofReal p) ν := by
  obtain ⟨G,Y,R,hg,hx'⟩ := (paper_iff hρ.le).mpr h
  have hh := mem (by linarith : 0 < p) hg.measured hg.positive (hg.power hp)
  have hc : MemLp (G ∘ project W) (ENNReal.ofReal p) ν :=
    hh.comp_measurePreserving (project_law W)
  refine hc.mono hx ?_
  filter_upwards [hx'] with z hz
  rw [Function.comp_apply,Real.norm_of_nonneg (hg.positive _)]
  exact hz

theorem one_ball_lp (hp : 2 ≤ p) (hρ : 0 < ρ) (h : Costs W π ρ p X a b r)
    {E : Set (ℕ → Ω)} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hE : MeasurableSet E)
    (hx : AEStronglyMeasurable X ν) (hm : Measurable (fun z => ‖X z‖))
    (he : ∀ u d, 0 ≤ d → d ≤ ρ →
      (ν).real {z | δ < ((ν)[E.indicator (fun _ => (1:ℝ)) |
        (rawInfo W (Metric.closedBall u d)).space]) z} ≤ ε) :
    MemLp (E.indicator X) (ENNReal.ofReal p) ν ∧
    eLpNorm (E.indicator X) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (δ^(1/p)*a + ε^(1/(2*p))*b + r) := by
  have hu := (h.memLp hp hρ hx).indicator hE
  refine ⟨hu,?_⟩
  have hp' : 0 < p := by linarith
  have he' := one_ball_event hp hρ h hδ hε hE hm he
  rw [hu.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top]
  unfold moment at he'
  simp only [norm_indicator_eq_indicator_norm,ENNReal.toReal_ofReal hp'.le,← one_div]
  exact ENNReal.ofReal_le_ofReal he'

#print axioms one_ball_lp
end Critical.Majorant
