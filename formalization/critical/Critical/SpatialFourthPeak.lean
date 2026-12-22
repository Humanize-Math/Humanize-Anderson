import Critical.SpatialFourthBounded
import Critical.TransitSparseBall

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthPeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthPeakProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


def peakFactor (o : Optic Z β) (q : Plan β) (ξ A H M : ℝ) :=
  2*gain o ξ * (initialCost o A ξ * Real.exp (6*speed β*M+H*priceFactor o q ξ))

theorem Channel.fourth_peak (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hh : Rare a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, Bare a z K → ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ L → Real.exp t ^ 2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ L →
          Fourth.Cost u (fourthPrice o q A K (peakFactor o q ξ A H M)*L^2) := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  rw [hM] at hp
  refine ⟨E,hE,hp,?_⟩
  intro z hz seed u top L hn ha
  obtain ⟨k,hk,h₁,h₂⟩ := final_index hm h.bottom
    (by linarith only [h.small.unit,h.pos])
  have bound (i : ℕ) (hl : i ≤ k) := (h₁ i hl)
  have im := h.image o u hA (bound k le_rfl)
  have hq := price_nn o q ξ
  have hs : width t k ^ 2 ≤ 64*a.τ := by
    refine (pow_le_pow_left₀ (width_pos _ _).le h₂ 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hm)]
    norm_num
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (gain_nn o q.beta ξ))
      (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos (6*speed β*M+H*priceFactor o q ξ)).le)
  refine h.fourth_bound (o := o) seed im.small hs top hA hp ?_ hn ha
  refine (regain h top hi hA ht.1 im ?_).1
  have hs : 0 ≤ speed β := div_nonneg q.beta.le (by norm_num)
  have hd := dynamic h o top hi hA ht.1 p.positive p.unit bound
  refine fun x => (hd.bound hs hq (mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a)))
    (initial_nn o q.beta hA ξ) p.far ?_ ht.2 x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (initial_nn o q.beta hA ξ))
  · intro y
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he z hz k y)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi'
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨hb,witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩
  · linarith only [mul_le_mul_of_nonneg_left hk hs]



end Critical.Shield.Spatial
