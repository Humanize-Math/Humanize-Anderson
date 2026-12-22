import Critical.TransitArcScalarMeanInterior
import Critical.TransitArcScalarMeanFirst

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


open Warm (shade shade_pos shade_le)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {F G : ℕ → ℝ → I → ℝ} {f u y : ℝ} {k : I}

structure MeanTravel (F G : ℕ → ℝ → I → ℝ) (tick : ℕ → ℝ) (i j : ℕ)
    (N σ r y f : ℝ) : Prop where
  wide : Wide N
  positive : 0 ≤ σ
  tiny : Ordered.Tiny f N
  count : ((Finset.Ico i j).card:ℝ) ≤ N^2/8
  mono : Monotone tick
  small : radiusTime y ≤ 1
  first : r ∈ Icc (tick i) (tick (i+1))
  columns : Each tick i j r y (fun l z => MeanColumn (F l z) (radiusTime z) N σ)
  speeds : Each tick i j r y (fun l z => MeanSpeed (F l) (G l) N σ z)
  moves : jumps tick (fun n z => Match.project (F n z)) i j ≤ σ/N
  turns : ∀ l ∈ Finset.Ico i j, TurnAt F tick (Real.exp (-f*N/64)*σ) l

theorem earlier_face (_hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hj : t ∈ Icc (tick j) (tick (j+1))) (hij : i ≤ j) (hu : u ∈ Icc r t) :
    ∃ l ∈ Icc i j, u ∈ Icc (tick l) (tick (l+1)) := by
  let S := (Finset.Icc i j).filter (fun n => u ≤ tick (n+1))
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hij,le_rfl⟩,hu.2.trans hj.2⟩⟩
  let l := S.min' hs
  obtain ⟨hl,ht⟩ := Finset.mem_filter.mp (S.min'_mem hs)
  have he : l ∈ Icc i j := Finset.mem_Icc.mp hl
  refine ⟨l,he,?_,ht⟩
  rcases he.1.eq_or_lt with h|h
  · rw [← h]
    exact hi.1.trans hu.1
  by_contra! h₀
  have ha : l-1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans he.2⟩,?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact h₀.le
  have hx : l ≤ l-1 := S.min'_le _ ha
  omega

theorem MeanTravel.moves_on {l m : ℕ} (h : MeanTravel F G tick i j N σ r y f)
    (hl : i ≤ l) (hm : m ≤ j) :
    jumps tick (fun n z => Match.project (F n z)) l m ≤ σ/N := by
  refine le_trans ?_ h.moves
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  exact Finset.Ico_subset_Ico hl hm

theorem MeanTravel.speed_on {l m : ℕ} (h : MeanTravel F G tick i j N σ r y f)
    (hl : i ≤ l) (hm : m ≤ j) (hu : r ≤ t) (hv : u ≤ y) :
    Each tick l m t u (fun n z => MeanSpeed (F n) (G n) N σ z) :=
  fun n hn z hz hx => h.speeds n ⟨hl.trans hn.1,hn.2.trans hm⟩ z hz
    ⟨hu.trans hx.1,hx.2.trans hv⟩

end Critical.Tangent.Cubic.Feed.Scalar
