import Critical.TransitArcShiftedEntry
import Critical.TransitArcShiftedVariance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShiftInsertSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShiftInsertOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

open ProbabilityTheory Shield.Method.Vary
variable {p : Cover ρ} {w : GridDrop.Budget ρ} {J : ℝ} {live : ℝ → Fin p.n → Set Ω}

structure Shifted (w : GridDrop.Budget ρ) (p : Cover ρ) (μ : Measure Ω)
    (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (σ A : ℝ) : Prop where
  start : ∀ᶠ h in 𝓝[>] (0:ℝ), variance (measuredSlope b r t a L σ h) μ ≤ A^2
  jump : ∀ᶠ h in 𝓝[>] (0:ℝ), Remote w p μ (insertionSlope p b f r t a L σ h) ∨
    variance (measuredSlope f r t a L σ h - measuredSlope b r t a L σ h) μ ≤ (A⁻¹)^4

theorem Shifted.insert (g : Shifted w p μ b f r t a L σ A)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Secure (b u) s a J ∧ Secure (b u) t a M ∧ Secure (f u) t a H ∧
      (b u).ref.D = (f u).ref.D)
    (h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), Secure (b (shiftBy r σ h)) t (a + h • L) M ∧
      Secure (f (shiftBy r σ h)) t (a + h • L) H)
    (hp : Mark P) (hq : Mark Q)
    (hd : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) s a z) (P z) r)
    (he : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (f u) t a z) (Q z) r)
    (hA : 0 < A) (hB : 0 < B) (hab : (A⁻¹)^4 ≤ B^2) (hf : w.D = 4) (hc : w.cost ≤ B^2)
    (hv : variance (ordinary (b r) t a 0) μ ≤ A^2)
    (hr : Remote w p μ (tile p b f r t a))
    (hm : ∀ u i, MeasurableSet (live u i))
    (hg : ∀ᶠ u in 𝓝 r, ∀ i, μ.real (live u i) ≤ w.J/2)
    (hoff : ∀ᶠ u in 𝓝 r, ∀ i z, (∀ l ∈ neighborhood p i 4, z ∉ live u l) →
      Clear p b f i z u) :
    Insertion μ (b r) (f r) t a L (changeScreen (b r) s t a P) Q σ A B := by
  obtain ⟨hb,hb',hs,hh⟩ := h₁.self_of_nhds
  have ht := hb'.positive
  have h₀ := hb.transport_mark hb' hp
  have hM := hb'.observed_mem L h₀ σ (μ:=μ)
  have hy : ∀ᵐ z ∂μ, Tendsto (fun h => measuredSlope b r t a L σ h z) (𝓝[>] 0)
      (𝓝 (observed (b r) t a L (changeScreen (b r) s t a P) σ z)) := by
    filter_upwards [hd] with z hz
    have H₁ := h₁.mono fun _ h => h.2.1
    exact measuredSlope_limit ht ha hl H₁ (h₂.mono fun _ h => h.1)
      (transfer (h₁.mono fun _ h => h.1) H₁ hz)
  have h₃ := hg.self_of_nhds
  have h₄ := hoff.self_of_nhds
  refine ⟨hA,hB,hv,right_variance hM ?_ hy,?_,?_⟩
  · filter_upwards [g.start,h₂] with h hh hu
    refine ⟨?_,hh⟩
    exact ((hu.1.ordinary_mem (μ:=μ) 0).sub (hb'.ordinary_mem 0)).const_mul _
  · refine (hr.scatter (hm r) (fun i => (h₃ i).trans (half_le_self w.rare)) ?_ ?_ hc).variance
    · rw [hf]
      exact fun i z hz => tile_off p (h₄ i z hz)
    intro z
    exact (unmarked (difference hb' hs hh z) (hs.symmetric z) _ _).trans (pair_sum p w.lower z)
  refine right_variance (Y:=fun h => measuredSlope f r t a L σ h - measuredSlope b r t a L σ h)
    ((hs.observed_mem L hq σ).sub hM) ?_ ?_
  · filter_upwards [g.jump,h₂,(shiftBy_tendsto r σ).eventually (hg.and (hoff.and h₁))]
      with h hmove hu hu'
    rcases hmove with hmove|hj
    case inr =>
      refine ⟨?_,hj.trans hab⟩
      exact (((hu.2.ordinary_mem (μ:=μ) 0).sub (hs.ordinary_mem 0)).const_mul _).sub
        (((hu.1.ordinary_mem (μ:=μ) 0).sub (hb'.ordinary_mem 0)).const_mul _)
    let G (i : Fin p.n) := live r i ∪ live (shiftBy r σ h) i
    have hm' (i) : MeasurableSet (G i) := (hm _ i).union (hm _ i)
    have hc' (i) : μ.real (G i) ≤ w.J := (measureReal_union_le _ _).trans
      ((add_le_add (h₃ i) (hu'.1 i)).trans_eq (add_halves _))
    have hj : Scatter μ (measuredSlope f r t a L σ h - measuredSlope b r t a L σ h)
        (ρ^2*(p.n*w.K)) B := by
      refine hmove.scatter hm' hc' ?_
        (insertionSlope_sum w.lower hb' hs hu.1 hu.2 hh hu'.2.2.2.2.2 p) hc
      rw [hf]
      intro i z hz
      exact insertionSlope_off (h₄ i z fun l hl h' => hz l hl (Or.inl h'))
        (hu'.2.1 i z fun l hl h' => hz l hl (Or.inr h'))
    exact ⟨hj.mem,hj.variance⟩
  filter_upwards [hy,he] with z hz hz'
  exact (measuredSlope_limit ht ha hl (h₁.mono fun _ h => h.2.2.1)
    (h₂.mono fun _ h => h.2) hz').sub hz

end Drop
end Critical.LinearFlow.Meter
