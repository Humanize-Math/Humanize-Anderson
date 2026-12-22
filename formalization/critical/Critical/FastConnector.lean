import Critical.FastChange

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

/-- The diagonal of the two linear terms in the change of
reference, minus the diagonal of the connected quadratic term. -/
def remainder (a : Kinetic) (K : ℝ → I → ℝ) (V Q : ℝ → I → Ω → ℝ)
    (s : ℝ) (j : I) (z : Ω) :=
  2*metricSymbol (-a) j*K s j*V s j z-Q s j z

def reference (a : Kinetic) (K : ℝ → I → ℝ) (V Q : ℝ → I → Ω → ℝ)
    (s : ℝ) (j : I) (z : Ω) :=
  metricSymbol (-a) j + remainder a K V Q s j z

variable {Q U : ℝ → I → Ω → ℝ} {K : ℝ → I → ℝ}

omit [MeasurableSpace Ω] in
theorem first_zero :
    reference a K V Q s 0 = fun z => -Q s 0 z := by
  ext z
  simp [reference,remainder,symbol_zero]

omit [MeasurableSpace Ω] in
theorem mixed_zero :
    remainder a K T U s 0 = fun z => -U s 0 z := by
  ext z
  simp [remainder,symbol_zero]

theorem cov_neg (μ : Measure Ω) (f g : Ω → ℝ) :
    cov μ (fun z => - f z) g = - cov μ f g := by
  simp only [cov,neg_mul,integral_neg]
  ring

theorem cancels_mean {f : I → Ω → ℝ}
    (h : ∀ j, Integrable (fun z => metricSymbol (-a) j+f j z) μ) :
    -a + ten (mean μ (fun j z => metricSymbol (-a) j+f j z)) = ten (mean μ f) := by
  have he : mean μ (fun j z => metricSymbol (-a) j+f j z) =
      metricSymbol (-a) + mean μ f := by
    ext j
    have hu : Integrable (f j) μ :=
      ((h j).sub (integrable_const (metricSymbol (-a) j))).congr
        (ae_of_all _ fun z => add_sub_cancel_left _ _)
    rw [mean,Pi.add_apply,mean,integral_add (integrable_const _) hu,
      integral_const,measureReal_univ_eq_one,one_smul]
  rw [he,ten_add,cancels,neg_neg,neg_add_cancel_left]

/-- Covariance variation in the moving reference, with the
two ordinary constant-mode factors kept separate. -/
theorem connected_derivative
    (d : Segment V (reference a K V Q) T (remainder a K T U))
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => Moment.drift μ (V s 0) (T s 0))
      (-2*cov μ (U t 0) (V t 0) - 2*cov μ (Q t 0) (T t 0)) t := by
  have h := mixed_derivative μ (d.ordinary 0) (d.physical 0) (d.metric 0) (d.mixed 0)
    (fun s hs => d.step s hs 0) (fun s hs => d.step' s hs 0) ht
  rw [first_zero,mixed_zero,cov_neg,cov_neg] at h
  convert h using 1
  ring

structure Connected (μ : Measure Ω) (D N W ξ : ℝ) (a : Kinetic)
    (K : ℝ → I → ℝ) (V T Q U : ℝ → I → Ω → ℝ) : Prop where
  fixed : raw μ N 0 (V 1) ∈ box D
  near : raw μ N a (V 0) ∈ box D
  covariance : ∀ s ∈ Ioo (0:ℝ) 1, |2*cov μ (Q s 0) (V s 0)| ≤ firstCost D N ξ a / N
  kinetic : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    |cosine (mean μ (remainder a K V Q s)) i j| ≤ firstCost D N ξ a / 2
  projected : |2*cov μ (V 0 0) (T 0 0)| ≤ baseCost D N ξ W / N
  initial : ∀ i j, |cosine (mean μ (T 0)) i j| ≤ baseCost D N ξ W / 2
  mixed : ∀ s ∈ Ioo (0:ℝ) 1,
    |2*cov μ (U s 0) (V s 0) + 2*cov μ (Q s 0) (T s 0)| ≤ mixedCost D N ξ W a / N
  difference : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    |cosine (mean μ (remainder a K T U s)) i j| ≤ mixedCost D N ξ W a / 2

theorem Connected.charges (h : Connected μ D N W ξ a K V T Q U)
    (d : Segment V (reference a K V Q) T (remainder a K T U)) :
    Charges μ D N W ξ a V (reference a K V Q) T (remainder a K T U) := by
  refine ⟨h.fixed,h.near,?_,?_,h.projected,h.initial,?_,h.difference⟩
  · intro s hs
    rw [first_zero,cov_swap,cov_neg,mul_neg,abs_neg]
    exact h.covariance s hs
  · intro s hs
    have hc := cancels_mean (μ := μ) (a := a) (f := remainder a K V Q s)
      (fun j => (d.metric j).int (Ioo_subset_Icc_self hs))
    unfold reference
    rw [hc]
    exact ten_bound _ (h.kinetic s hs)
  intro s hs
  rw [first_zero,mixed_zero,cov_neg,cov_neg]
  rw [mul_neg,mul_neg,← neg_add,abs_neg]
  exact h.mixed s hs

end Critical.LinearFlow.Meter
