import PaperAlignment.LinearMeasurement

/-! The two ends of the auxiliary segment are arbitrary. Only the difference
of their kinetic coordinates enters the first and mixed moment charges. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 400000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a m : Kinetic}

open PAM4D TwoLoop.Return.Difference
local notation "I" => Grid 4
variable {F H : ℝ → I → ℝ} {V X T Y : ℝ → I → Ω → ℝ}

structure Translated (μ : Measure Ω) (D N W ξ : ℝ) (a m : Kinetic)
    (V X T Y : ℝ → I → Ω → ℝ) : Prop where
  fixed : raw μ N m (V 1) ∈ box D
  near : raw μ N a (V 0) ∈ box D
  covariance : ∀ s ∈ Ioo (0:ℝ) 1, |2*cov μ (V s 0) (X s 0)| ≤ firstCost D N ξ (a-m) / N
  kinetic : ∀ s ∈ Ioo (0:ℝ) 1, ‖-(a-m) + ten (mean μ (X s))‖ ≤ firstCost D N ξ (a-m)
  projected : |2*cov μ (V 0 0) (T 0 0)| ≤ baseCost D N ξ W / N
  initial : ∀ i j, |cosine (mean μ (T 0)) i j| ≤ baseCost D N ξ W / 2
  connected : ∀ s ∈ Ioo (0:ℝ) 1,
    |2*cov μ (Y s 0) (V s 0)+2*cov μ (X s 0) (T s 0)| ≤ mixedCost D N ξ W (a-m) / N
  difference : ∀ s ∈ Ioo (0:ℝ) 1,
    ∀ i j, |cosine (mean μ (Y s)) i j| ≤ mixedCost D N ξ W (a-m) / 2

private theorem scaled_sub {x y : ℝ} (hn : 0 < N) (h : |x-y| ≤ B/N) :
    ‖N*x-N*y‖ ≤ B := by
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hn,mul_comm]
  exact (le_div_iff₀ hn).mp h

theorem Translated.change (h : Translated μ D N W ξ a m V X T Y) (hn : 0 < N)
    (d : Segment V X T Y) :
    Change D N W ξ (a-m) (raw μ N m (V 1)) (raw μ N a (V 0))
      (shift μ N (V 1) (T 1)) (shift μ N (V 0) (T 0)) := by
  have hv := variance_bound μ (d.ordinary 0) (d.metric 0)
    (fun s hs => d.step s hs 0) h.covariance
  have ht := mixed_bound μ (d.ordinary 0) (d.physical 0) (d.metric 0) (d.mixed 0)
    (fun s hs => d.step s hs 0) (fun s hs => d.step' s hs 0) h.connected
  refine ⟨h.fixed,h.near,?_,?_,?_⟩
  · rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    refine max_le (scaled_sub hn hv) ?_
    have he := kinetic_change (N := N) μ d.ordinary d.metric d.step h.kinetic
    simp only [raw,zero_add] at he ⊢
    convert he using 2
    abel
  · rw [Prod.norm_def]
    refine max_le ?_ (ten_bound _ h.initial)
    rw [shift,Real.norm_eq_abs,abs_mul,abs_of_pos hn,drift_eq,mul_comm]
    exact (le_div_iff₀ hn).mp h.projected
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ (kinetic_mixed μ d.physical d.mixed d.step'
    (fun s hs => ten_bound _ (h.difference s hs)))
  exact scaled_sub hn ht
end Critical.LinearFlow.Meter
