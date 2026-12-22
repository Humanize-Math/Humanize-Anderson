import Critical.FastDirections

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic}

open PAM4D TwoLoop.Return.Difference
local notation "I" => Grid 4
variable {F H : ℝ → I → ℝ} {V X T Y : ℝ → I → Ω → ℝ}

/-- Variation along the auxiliary measurement segment at a fixed
regular physical parameter. The cut-off dependent domination constants
are used only to justify differentiating expectations. -/
structure Segment (V X T Y : ℝ → I → Ω → ℝ) where
  ordinary : ∀ k, Moment 0 1 (fun s => V s k)
  physical : ∀ k, Moment 0 1 (fun s => T s k)
  metric : ∀ k, Moment 0 1 (fun s => X s k)
  mixed : ∀ k, Moment 0 1 (fun s => Y s k)
  step : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k z, HasDerivAt (fun r => V r k z) (X s k z) s
  step' : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k z, HasDerivAt (fun r => T r k z) (Y s k z) s

def firstCost (D N ξ : ℝ) (a : Kinetic) := D*N^ξ*‖a‖
def baseCost (D N ξ W : ℝ) := D*N^ξ*(W/N)
def mixedCost (D N ξ W : ℝ) (a : Kinetic) := D*N^(2*ξ)*(W/N)*‖a‖

structure Charges (μ : Measure Ω) (D N W ξ : ℝ) (a : Kinetic)
    (V X T Y : ℝ → I → Ω → ℝ) : Prop where
  fixed : raw μ N 0 (V 1) ∈ box D
  near : raw μ N a (V 0) ∈ box D
  covariance : ∀ s ∈ Ioo (0:ℝ) 1, |2*cov μ (V s 0) (X s 0)| ≤ firstCost D N ξ a / N
  kinetic : ∀ s ∈ Ioo (0:ℝ) 1, ‖-a + ten (mean μ (X s))‖ ≤ firstCost D N ξ a
  projected : |2*cov μ (V 0 0) (T 0 0)| ≤ baseCost D N ξ W / N
  initial : ∀ i j, |cosine (mean μ (T 0)) i j| ≤ baseCost D N ξ W / 2
  connected : ∀ s ∈ Ioo (0:ℝ) 1,
    |2*cov μ (Y s 0) (V s 0)+2*cov μ (X s 0) (T s 0)| ≤ mixedCost D N ξ W a / N
  difference : ∀ s ∈ Ioo (0:ℝ) 1,
    ∀ i j, |cosine (mean μ (Y s)) i j| ≤ mixedCost D N ξ W a / 2

private theorem scale_sub {x y : ℝ} (hn : 0 < N) (h : |x-y| ≤ B/N) :
    ‖N*x-N*y‖ ≤ B := by
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hn,mul_comm]
  exact (le_div_iff₀ hn).mp h

theorem Charges.change (h : Charges μ D N W ξ a V X T Y) (hn : 0 < N)
    (d : Segment V X T Y) :
    Change D N W ξ a (raw μ N 0 (V 1)) (raw μ N a (V 0))
      (shift μ N (V 1) (T 1)) (shift μ N (V 0) (T 0)) := by
  have hv := variance_bound μ (d.ordinary 0) (d.metric 0)
    (fun s hs => d.step s hs 0) h.covariance
  have ht := mixed_bound μ (d.ordinary 0) (d.physical 0) (d.metric 0) (d.mixed 0)
    (fun s hs => d.step s hs 0) (fun s hs => d.step' s hs 0) h.connected
  refine ⟨h.fixed,h.near,?_,?_,?_⟩
  · rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    exact max_le (scale_sub hn hv)
      (kinetic_change (N := N) μ d.ordinary d.metric d.step h.kinetic)
  · rw [Prod.norm_def]
    refine max_le ?_ (ten_bound _ h.initial)
    rw [shift,Real.norm_eq_abs,abs_mul,abs_of_pos hn,drift_eq,mul_comm]
    exact (le_div_iff₀ hn).mp h.projected
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ (kinetic_mixed μ d.physical d.mixed d.step'
    (fun s hs => ten_bound _ (h.difference s hs)))
  exact scale_sub hn ht

end Critical.LinearFlow.Meter

