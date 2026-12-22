import Critical.TransitArcPrefixLocal


noncomputable section
namespace Critical.LinearFlow.Meter.Drop
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Seed Shield.Method.Vary ProbabilityTheory
open scoped FixedMass InnerProductSpace
set_option maxHeartbeats 180000
local notation "Op" => UnitTorusOperator

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} 
  {b f : ℝ → Modes.Sample Ω} {r s t β N σ ρ C Z κ : ℝ} {a L : Coordinates.Kinetic}
  {p : Cover ρ} {P Q : Ω → Op}


open GridDrop

variable {d d' : GridDrop.Budget ρ} {F : Fin p.n → Ω → ℝ}

private theorem tail_mono (hH : d.H ≤ d'.H) (hE : d.E ≤ d'.E) (hk : d'.κ ≤ d.κ/2)
    {r : ℝ} (hr : d'.H*ρ ≤ r) : tail d r ≤ tail d' r := by
  have he := (le_div_iff₀ d.lower).mpr hr
  have hu := mul_le_mul_of_nonneg_left he d'.decay.le
  have hv := mul_le_mul_of_nonneg_right hk ((d.sep.le.trans hH).trans he)
  unfold tail
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul hE (Real.exp_le_exp.mpr (by
    linarith only [hu,hv,mul_pos d.decay d.sep])) (Real.exp_pos _).le d'.small

theorem Remote.loosen (h : Remote d p μ F)
    (hH : d.H ≤ d'.H) (hE : d.E ≤ d'.E) (hk : d'.κ ≤ d.κ/2)
    (hK : d.K ≤ d'.K) (hU : d.U ≤ d'.U) : Remote d' p μ F := by
  refine ⟨h.positive.trans_le hK,h.fee.trans_le hE,h.meas,fun i z => (h.bound i z).trans hK,
    fun i => (h.fourth i).trans hU,?_⟩
  intro i j hij
  obtain ⟨U,V,hu,hv,hi,hb,h₁,h₂⟩ :=
    h.far i j ((mul_le_mul_of_nonneg_right hH d.lower.le).trans hij)
  have he := pow_le_pow_left₀ (by have := d.small; unfold tail; positivity)
    (tail_mono hH hE hk hij) 2
  exact ⟨U,V,hu,hv,hi,hb.trans (pow_le_pow_left₀ d.size hK _),h₁.trans he,h₂.trans he⟩

structure Moving (d : GridDrop.Budget ρ) (p : Cover ρ) (μ : Measure Ω)
    (b f : ℝ → Modes.Sample Ω) (r s t : ℝ) (a L : Coordinates.Kinetic)
    (P Q : Ω → Op) (σ F : ℝ) : Prop where
  initialMark : variance (observed (b r) t a L (changeScreen (b r) s t a P) σ) μ ≤ F^2
  moving : ∀ᶠ u in 𝓝[≠] r,
    Remote d p μ (tileSecant p b f r t a L (changeScreen (b r) s t a P) Q σ u)

theorem Moving.complete (h : Moving d p μ b f r s t a L P Q σ N)
    (hH : d.H ≤ d'.H) (hE : d.E ≤ d'.E) (hk : d'.κ ≤ d.κ/2)
    (hK : d.K ≤ d'.K) (hU : d.U ≤ d'.U)
    (hV : variance (ordinary (b r) t a 0) μ ≤ N^2)
    (h₀ : Remote d' p μ (tile p b f r t a)) :
    LocalData d' p μ b f r s t a L P Q σ N :=
  ⟨hV,h.initialMark,h₀,h.moving.mono (fun _ hm => hm.loosen hH hE hk hK hU)⟩

end Critical.LinearFlow.Meter.Drop
