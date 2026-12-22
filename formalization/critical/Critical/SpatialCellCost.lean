import Critical.SpatialCell

/-! Scale-localized L² bound on each cell with no loss in the
physical length. The same exceptional set serves all admissible
cell widths and all bounded sources. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

open ShortTest.ShortAt

def cellCost (o : Optic Z β) (q : Plan β) (A ξ H : ℝ) :=
  Real.exp (o.ξ*(1+2*Real.pi)) * 64 * (2*gain o ξ) *
    (initialCost o A ξ * Real.exp (H*priceFactor o q ξ))

theorem cellCost_nn (o : Optic Z β) (q : Plan β) (hA : 0 ≤ A) (ξ H : ℝ) :
    0 ≤ cellCost o q A ξ H := by
  have := initial_nn o q.beta hA ξ
  have := gain_nn o q.beta ξ
  unfold cellCost
  positivity

open Classical in
def GoodAt (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (t : ℝ) (p : Threshold o q ξ) (H : ℝ) (z : Space Ω) : Prop :=
  ∀ (k : ℕ) (x : UnitTorus),
    (((Finset.range k).filter (exception a W j t (o.κ/6) o.γ p.d p.K z x)).card:ℝ) ≤ H

theorem Channel.cell (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (he : GoodAt a W₀ j t p H z)
    (top : Top (a.pre j) z u (Real.exp t) ξ A)
    (hv : 0 < v) (hb : a.τ ≤ v^2) (hu : v ≤ Real.exp t)
    {E : Set UnitTorus} (hE : MeasurableSet E) (hx : E ⊆ Metric.closedBall x v) :
    ‖cellProject E hE u‖ ≤ cellCost o q A ξ H * v^2 * (Real.exp t/v)^(1/4:ℝ) := by
  classical
  obtain ⟨k,hk,h₁,h₂⟩ := depth hv hu (by linarith only [h.small.unit,h.pos])
  have hh (i : ℕ) (hl : i ≤ k) := hb.trans (hk i hl)
  have im := h.image o u hA (hh k le_rfl)
  have hq := price_nn o q ξ
  have hd := dynamic h o top hi hA ht.1 p.positive p.unit hh
  have h₀ : 0 ≤ speed β := div_nonneg q.beta.le (by norm_num)
  have hs : ∀ x, ((red k (slope o t) (payment o a W₀ j t p.d ξ z)
      (speed β) p.R x).card:ℝ)*priceFactor o q ξ ≤ H*priceFactor o q ξ := by
    intro x
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he k x)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hr,ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr,witnessed p (hh (i+1) (Finset.mem_range.mp hr)) ha⟩
  have hn := initial_nn o q.beta hA ξ
  have hg := gain_nn o q.beta ξ
  have hy := hd.bound h₀ hq (mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a))) hn
    p.far hs ht.2
  have hr := (regain h top hi hA ht.1 im hy).1 x
  have hc := project_cell hE hx im.small h₁ o.hi.le hr
  rw [Real.exp_add] at hc
  refine hc.trans ?_
  have hw := pow_le_pow_left₀ (width_pos t k).le h₂ 2
  have ht := depth_growth q.short hv (hk k le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht (Real.exp_pos (H*priceFactor o q ξ)).le) hn)
      (by positivity)) (by positivity) (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  unfold cellCost
  ring

end Critical.Shield.Spatial
