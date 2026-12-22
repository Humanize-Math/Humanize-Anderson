import Critical.AnnulusFreeOffset

/-! Uniform peripheral control and offset averaging for local expansions. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 365000

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}

def panel (ν : Measure UnitTorus) (u : ∀ x, Trial r α x N θ C R g m hm)
    (z : Ω) : ℝ := ∫ x, (u x).read z ∂ν

variable (ν : Measure UnitTorus) [IsProbabilityMeasure ν]
  (u : ∀ x, Trial r α x N θ C R g m hm)

theorem panel_bill (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hg : 0 < g)
    (h : Measurable (fun p : UnitTorus × Ω => (u p.1).read p.2))
    (hs : ∀ (k : Step L) (y : UnitTorus), L/(n:ℝ) ≤ dist y (y + displacement n k)) :
    Bill μ (panel ν u) ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g)) := by
  have hn := hl.positive
  refine average_bill (Y:=fun x => (u x).read) h (by positivity) ?_
  intro x
  exact ((u x).estimate hl hr hg (fun i k => hl.separation.trans (hs k _))).bound

theorem panel_transfer (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hg : 0 < g)
    (h : Measurable (fun p : UnitTorus × Ω => (u p.1).read p.2))
    (hs : ∀ (k : Step L) (y : UnitTorus), L/(n:ℝ) ≤ dist y (y + displacement n k))
    {E : Type*} [NormedAddCommGroup E] {X : Ω → E} {s : Set Ω} {H : ℝ}
    {D : Ω → ℝ} (hD : Bill (μ.restrict s) D H)
    (hc : ∀ᵐ z ∂μ.restrict s, ‖X z‖ ≤ |panel ν u z| + D z) :
    eLpNorm X 128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g) + H) :=
  (panel_bill ν u hl hr hg h hs).compare hD hc

end Critical.Tangent.FreeSum
