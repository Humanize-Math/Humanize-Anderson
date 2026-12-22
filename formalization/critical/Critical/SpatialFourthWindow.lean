import Critical.SpatialFourthFlexible

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthWindowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


namespace Flexible
variable {θ : ℝ}
def peakFactor (o : Optic Z β) (q : Plan β) (ξ A H θ M : ℝ) :=
  2*gain o ξ * (initialCost o A ξ * Real.exp (6*θ*M+H*priceFactor o q ξ))

theorem bound (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ θ) (hs : 0 < θ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H θ (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hh : Rare a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, ∀ {u}, Top (a.pre j) z u (Real.exp t) ξ A →
        ∀ {τ}, a.τ ≤ τ → τ ≤ Real.exp t^2 → ∃ s, Small s ∧ Real.sqrt τ ≤ s ∧
          s ≤ 8*Real.sqrt τ ∧ ∀ x, W x s o.ξ u ≤ s^2*peakFactor o q ξ A H θ M := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  rw [hM] at hp
  refine ⟨E,hE,hp,?_⟩
  intro z hz u top τ hτ hτ'
  obtain ⟨k,hk,h₁,h₂⟩ := final_index (hm.trans hτ) hτ'
    (by linarith only [h.small.unit,h.pos])
  have bound (i : ℕ) (hl : i ≤ k) := hτ.trans (h₁ i hl)
  have im := h.image o u hA (bound k le_rfl)
  have hq := price_nn o q ξ
  refine ⟨width t k,im.small,Real.sqrt_le_sqrt ((h₁ k le_rfl).trans
    (le_mul_of_one_le_left (stage_pos t k).le (by norm_num))),h₂,?_⟩
  refine (regain h top hi hA ht.1 im ?_).1
  have hd := dynamic h o top hi hA ht.1 p.positive p.unit bound
  refine fun x => (hd.bound hs.le hq (mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a)))
    (initial_nn o q.beta hA ξ) p.far ?_ ht.2 x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (initial_nn o q.beta hA ξ))
  · intro y
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he z hz k y)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi'
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨hb,witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩
  · linarith only [mul_le_mul_of_nonneg_left hk hs.le]




end Flexible
end Critical.Shield.Spatial
