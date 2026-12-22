import Critical.SpatialNestPair
import Critical.SpatialTotalPackets

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalNestPairF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalNestPairP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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

variable {ζ₀ : Depth}

open scoped Classical

def Rare (ζ₀ : Depth) (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (T b γ d K H : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*a.i.length)) ∧
    ∀ z ∉ E, ∀ (h : ℕ) (x : UnitTorus),
      (((Finset.range h).filter (exception a W j T b γ d K z x)).card:ℝ) ≤ H

theorem rare_pair (hm : 1 ≤ (ζ₀.val*a.i.length))
    (hf : Few (Method.supply P) (flagged a W₀ j T K) (ζ₀.val*a.i.length) F)
    (hg : Few (Method.supply P) (highSlot a j T b γ d K) (ζ₀.val*a.i.length) G) :
    Rare ζ₀ a W₀ j T b γ d K (F+G) := by
  classical
  obtain ⟨E,he,hp,hf⟩ := hf
  obtain ⟨U,hu,hq,hg⟩ := hg
  refine ⟨E ∪ U,he.union hu,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add hp hq).trans ?_)
    rw [← two_mul,show -8*(ζ₀.val*a.i.length) = 14*(ζ₀.val*a.i.length) + (-22 * (ζ₀.val*a.i.length)) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hm,Real.add_one_le_exp (14*(ζ₀.val*a.i.length))]) (Real.exp_pos _).le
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


end Critical.Shield.Spatial.Deep

