import PaperAlignment.CommonSegmentFinish
import PaperAlignment.CommonSegmentWindow
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentCumulantsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentCumulantsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

theorem SegmentBandBounds.compare (h : SegmentBandBounds μ d t a m P N A B)
    (g : SegmentSafe d t a m M) (p : Mark P) (hn : 0 < N) (ha : shellConstant*A ≤ D*N^ξ) :
    ‖reading μ N t d m - reading μ N t d a‖ ≤ firstCost D N ξ (a-m) := by
  let r := g.measurements p
  have hc := variance_bound μ (r.ordinary 0) (r.metric 0)
    (fun s hs => r.step s hs 0) (B := firstCost D N ξ (a-m)/N) (by
      intro s hs
      rw [first_zero,cov_swap,cov_neg,mul_neg,abs_neg]
      exact h.covariance g p hn ha hs)
  have he := kinetic_change (N := N) μ r.ordinary r.metric r.step
    (a := a-m) (B := firstCost D N ξ (a-m)) (by
      intro s hs
      have hh := cancels_mean (μ := μ) (a := a-m) (f := remainder (a-m) (segmentFree t a m)
        (fun s => ordinary d t (segmentAt a m s)) (segmentEnergy d t a m) s)
        (fun j => (r.metric j).int (Ioo_subset_Icc_self hs))
      unfold reference
      rw [hh]
      exact ten_bound _ (h.kinetic g ha hs))
  simp only [segmentAt_zero,segmentAt_one] at hc he
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ ?_
  · rw [reading,reading,raw,raw,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hn,mul_comm]
    exact (le_div_iff₀ hn).mp hc
  simp only [reading,raw,zero_add] at he ⊢
  convert he using 2
  abel

/-- The fixed-reading box follows from a variance margin at the
moving symbol and a bound for the ten angular means there. -/
theorem SegmentBandBounds.cumulants (h : SegmentBandBounds μ d t a m P N A B)
    (g : SegmentSafe d t a m M) (p : Mark P) (hn : 0 < N) (hw : 0 < W)
    (f : Finish μ d t a L P W N R ε H)
    (ha : shellConstant*A ≤ D*N^ξ) (hb : shellConstant*B ≤ D*N^(2*ξ)*(W/N))
    (hH : ε+1024*H ≤ D*N^ξ)
    (h₁ : 1/D + firstCost D N ξ (a-m) ≤ N*primary μ d t a)
    (h₂ : N*primary μ d t a + firstCost D N ξ (a-m) ≤ D)
    (h₃ : ‖a‖+ε+firstCost D N ξ (a-m) ≤ radius) :
    SegmentCumulants μ D N W ξ t a m d P := by
  have he := h.compare g p hn ha
  have hp := (norm_nonneg _).trans he
  have hc : reading μ N t d a = (N*primary μ d t a, a+ten (mean μ (ordinary d t a))) := by
    rw [reading,raw,primary,g.origin.ordinary_cov]
  have h₄ : ‖(reading μ N t d a).2‖ + firstCost D N ξ (a-m) ≤ radius := by
    rw [hc]
    exact (add_le_add_right ((norm_add_le _ _).trans (add_le_add le_rfl
      (ten_bound _ f.mean))) _).trans h₃
  have hf : reading μ N t d m ∈ box D := box_of_gap he
    (by rw [hc]; exact h₁) (by rw [hc]; exact h₂) h₄
  have hu : reading μ N t d a ∈ box D := box_of_gap (v := reading μ N t d a)
    (C := firstCost D N ξ (a-m)) (by rw [sub_self,norm_zero]; exact hp)
    (by rw [hc]; exact h₁) (by rw [hc]; exact h₂) h₄
  have hj := (norm_nonneg _).trans f.direction
  refine ⟨?_,?_,fun _ hs => h.covariance g p hn ha hs,fun _ hs => h.kinetic g ha hs,?_,?_,
    fun _ hs => h.mixed g p hn hb hs,fun _ hs => h.difference g p hb hs⟩
  · simpa only [segmentAt_one] using hf
  · simpa only [segmentAt_zero] using hu
  · simpa only [segmentAt_zero] using
      f.segment_projected g p hn hw (show H+ε ≤ D*N^ξ by linarith only [hH,hj])
  · simpa only [segmentAt_zero] using f.initial hn hw hH

#print axioms SegmentBandBounds.cumulants

end Critical.LinearFlow.Meter
