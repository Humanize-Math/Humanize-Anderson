import Critical.AnnulusFreePanel

/-! A local representation of a complex physical coefficient.
No smoothness of the offset-dependent readouts is needed. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance annularCostRepresentationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularCostRepresentationVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ}
  {n L : ℕ} [NeZero n] {N θ C R g m H : ℝ} {hm : 4*L ≤ n}
  {X : Ω → ℂ} {s : Set Ω}

def Represents (r : Regions UnitTorus μ) (N θ C R g m H : ℝ) (hm : 4*L ≤ n)
    (X : Ω → ℂ) (s : Set Ω) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : ∀ x, Trial r α x N θ C R g m hm),
    Measurable (fun p : UnitTorus × Ω => (u p.1).read p.2) ∧
    ∃ D : Ω → ℝ, Bill (μ.restrict s) D H ∧
      ∀ᵐ z ∂μ.restrict s, ‖X z - (panel volume u z : ℂ)‖ ≤ D z

theorem Represents.bill (a : Represents r N θ C R g m H hm X s)
    (hl : Clearance N θ C n L) (hg : 0 < g)
    (hs : ∀ (k : Step L) (y : UnitTorus), L/(n:ℝ) ≤ dist y (y + displacement n k)) :
    eLpNorm X 128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g) + H) := by
  obtain ⟨α,f,u,hu,D,hD,he⟩ := a
  have hr : 0 ≤ R := by
    by_contra! hR
    have hq : 0 < allowance N θ := lt_of_lt_of_le (by norm_num) hl.large
    exact (not_lt_of_ge (u 0).signal.nn) (mul_neg_of_pos_of_neg hq hR)
  refine panel_transfer volume u hl hr hg hu hs hD ?_
  filter_upwards [he] with z hz
  have hh := sub_le_iff_le_add.mp ((norm_sub_norm_le (X z) (panel volume u z : ℂ)).trans hz)
  rw [Complex.norm_real,Real.norm_eq_abs,add_comm] at hh
  exact hh

end Critical.Tangent.FreeSum
