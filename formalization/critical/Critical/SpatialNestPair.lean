import Critical.SpatialNestCover

/-! The two exceptional counts can be obtained on different
high-probability sets, with independent spacing constants. -/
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

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}



variable {T b γ K F G : ℝ}

def flagged (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (T K : ℝ) (z : Space Ω) (x : UnitTorus) (i : ℕ) : Prop :=
  let s := stepRadius T i
  a.τ ≤ quarterTime T i ∧
    ∃ l < j, s^2 ≤ a.r.t (l+1) ∧ a.r.t (l+1) ≤ K*s^2 ∧
      ∃ u, dist x u ≤ K*s ∧ (Reset.sheet W a ⌊a.i.length⌋₊ l).m z u ≠ 0

def highSlot (a : Course (Space Ω) m) (j : ℕ) (T b γ d K : ℝ)
    (z : Space Ω) (x : UnitTorus) (i : ℕ) : Prop :=
  let s := stepRadius T i
  a.τ ≤ quarterTime T i ∧
    ∃ (y : Contact (Space Ω) β) (u : UnitTorus), Frozen a (lastAt a.r j (s^2)) s y ∧
        dist x u ≤ K*s ∧ ¬ LocalSlot y z s b γ d u

theorem rare_pair (hm : 1 ≤ a.i.length)
    (hf : Few (Method.supply P) (flagged a W₀ j T K) a.i.length F)
    (hg : Few (Method.supply P) (highSlot a j T b γ d K) a.i.length G) :
    Rare a W₀ j T b γ d K (F+G) := by
  classical
  obtain ⟨E,he,hp,hf⟩ := hf
  obtain ⟨U,hu,hq,hg⟩ := hg
  refine ⟨E ∪ U,he.union hu,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add hp hq).trans ?_)
    rw [← two_mul,show -8*a.i.length = 14*a.i.length + (-22*a.i.length) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hm,Real.add_one_le_exp (14*a.i.length)]) (Real.exp_pos _).le
  intro z hz h x
  let s := Finset.range h
  have he : s.filter (exception a W₀ j T b γ d K z x) ⊆
      s.filter (flagged a W₀ j T K z x) ∪ s.filter (highSlot a j T b γ d K z x) := by
    intro i hi
    obtain ⟨hi,hτ,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_union.mpr (h.symm.imp
      (fun he => Finset.mem_filter.mpr ⟨hi,hτ,he⟩)
      (fun he => Finset.mem_filter.mpr ⟨hi,hτ,he⟩))
  have hc := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc'
  exact hc'.trans (add_le_add (hf z (fun h => hz (.inl h)) h x)
    (hg z (fun h => hz (.inr h)) h x))

end Critical.Shield.Spatial
