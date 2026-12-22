import Critical.Metric

/-! The distance in the finite-cutoff criterion, with both constants equal to one. -/
noncomputable section
namespace Critical.Paper.BL
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
set_option maxHeartbeats 440000

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def Test (f : Z → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x-f y| ≤ dist x y

theorem Test.cont {f : Z → ℝ} (h : Test f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K:=1) (f:=f)
    (fun x y => by simpa [Real.dist_eq] using h.2 x y)).continuous

def values (μ ν : ProbabilityMeasure Z) : Set ℝ :=
  {r | ∃ f : Z → ℝ, Test f ∧
    r = |(∫ x, f x ∂(μ : Measure Z)) - ∫ x, f x ∂(ν : Measure Z)|}

def ld (μ ν : ProbabilityMeasure Z) : ℝ := sSup (values μ ν)

variable (μ ν ρ : ProbabilityMeasure Z)

theorem zero_mem : (0:ℝ) ∈ values μ ν := by
  refine ⟨fun _ => 0,⟨by simp,?_⟩,by simp⟩
  intro x y
  simpa using (dist_nonneg : 0 ≤ dist x y)

theorem bound {r} (h : r ∈ values μ ν) :
    r ≤ 3 * levyProkhorovDist (μ : Measure Z) (ν : Measure Z) := by
  obtain ⟨_,hf,rfl⟩ := h
  exact integral_BL_le_three_lp _ _ hf.cont hf.1 hf.2

theorem test_le {f : Z → ℝ} (h : Test f) :
    |(∫ x, f x ∂(μ : Measure Z)) - ∫ x, f x ∂(ν : Measure Z)| ≤ ld μ ν :=
  le_csSup (show BddAbove (values μ ν) from ⟨_,fun _ h => bound μ ν h⟩)
    (show _ ∈ values μ ν from ⟨f,h,rfl⟩)

theorem nonneg : 0 ≤ ld μ ν :=
  le_csSup (show BddAbove (values μ ν) from ⟨_,fun _ h => bound μ ν h⟩) (zero_mem μ ν)

theorem le_iff {D : ℝ} : ld μ ν ≤ D ↔
    ∀ f : Z → ℝ, Test f →
    |(∫ x, f x ∂(μ : Measure Z)) - ∫ x, f x ∂(ν : Measure Z)| ≤ D := by
  refine ⟨fun hd _ hf => (test_le μ ν hf).trans hd,fun h => ?_⟩
  refine csSup_le ⟨0,zero_mem μ ν⟩ ?_
  rintro r ⟨f,hf,rfl⟩
  exact h f hf

theorem le_lp : ld μ ν ≤ 3 * levyProkhorovDist (μ : Measure Z) (ν : Measure Z) :=
  csSup_le ⟨0,zero_mem μ ν⟩ (fun _ h => bound μ ν h)

theorem comm : ld μ ν = ld ν μ := by
  have aux (a b : ProbabilityMeasure Z) : ld a b ≤ ld b a := by
    refine (le_iff a b).mpr ?_
    intro f hf
    rw [abs_sub_comm]
    exact test_le b a hf
  exact le_antisymm (aux μ ν) (aux ν μ)

theorem self : ld μ μ = 0 := by
  refine le_antisymm ((le_iff μ μ).mpr ?_) (nonneg μ μ)
  intro f hf
  simp

theorem triangle : ld μ ρ ≤ ld μ ν + ld ν ρ := by
  apply (le_iff μ ρ).mpr
  intro f hf
  exact (abs_sub_le _ _ _).trans (add_le_add (test_le μ ν hf) (test_le ν ρ hf))

end Critical.Paper.BL
