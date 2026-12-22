import Critical.SpatialNestBudget
import Critical.SeedPacking

/-! A single event suffices for all points of the torus. The events
on the net need only contain the corresponding original tests, which
may involve a supremum over an uncountable set. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}


variable {T c : ℝ} {h : ℕ} {F : Z → UnitTorus → ℕ → Prop}
open Set

def limitCount (h : ℕ) (c : ℝ) : ℝ := ((h+1)*(separationCount c+1) : ℕ)

open Classical in
def Few (μ : Measure Z) (F : Z → UnitTorus → ℕ → Prop) (M H : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ μ.real E ≤ Real.exp (-22*M) ∧
    ∀ z ∉ E, ∀ (k : ℕ) (x : UnitTorus), (((Finset.range k).filter (F z x)).card:ℝ) ≤ H

def Majorized (μ : Measure Z) (F : Z → UnitTorus → ℕ → Prop) (τ T M c : ℝ) (h : ℕ) : Prop :=
  ∀ x : UnitTorus, ∃ E : ℕ → Set Z,
    Nested μ E (possible τ T M) h (Real.exp (-c*M)) (Real.exp (-48*M)) ∧
      ∀ i ∈ possible τ T M, ∀ y, dist y x ≤ stepRadius T i → ∀ z, F z y i → z ∈ E i

theorem Majorized.few [IsProbabilityMeasure μ] (r : Majorized μ F τ T M c h)
    (ht : T ≤ 0) (hτ : Real.exp (-6*M) ≤ τ) (hm : 1 ≤ M)
    (hc : 0 < c) (hk : (separationCount c:ℝ) ≤ M)
    (hl : ∀ z x i, F z x i → τ ≤ quarterTime T i) :
    Few μ F M (limitCount h c) := by
  classical
  have hw := Real.exp_pos (-3*M)
  have hu : Real.exp (-3*M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hm])
  obtain ⟨p⟩ := cover hw
  choose E he hs using r
  let B (i : Fin p.n) := many (E (p.center i)) (possible τ T M) h (separationCount c)
  let V := ⋃ i, B i
  refine ⟨toMeasurable μ V,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    change μ.real V ≤ _
    refine (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum
      (fun i _ => (he (p.center i)).estimate hm hc hk)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := p.number hw hu
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(-3*M) = -12*M by push_cast; ring] at hn
    rw [show -34*M = -12*M + (-22*M) by ring,Real.exp_add,← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hn
  · intro z hz k x
    have hz' : z ∉ B (p.label x) :=
      fun h => hz (subset_toMeasurable μ V (mem_iUnion.mpr ⟨p.label x,h⟩))
    have hh : (Finset.range k).filter (F z x) ⊆
        (possible τ T M).filter (fun i => z ∈ E (p.center (p.label x)) i) := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      have hp := mem_possible ht hτ (hl z x i hh)
      exact Finset.mem_filter.mpr ⟨hp,hs _ i hp x ((p.near x).trans
        (radius_min hτ (hl z x i hh))) z hh⟩
    exact Nat.cast_le.mpr ((Finset.card_le_card hh).trans (lt_of_not_ge hz').le)

end Critical.Shield.Spatial
