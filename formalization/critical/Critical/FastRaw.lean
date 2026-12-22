import Critical.FastConnector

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

/-- The domination constants are local to the fixed ultraviolet
cutoff and need not be uniform in N. -/
structure Row (f : ℝ → Ω → ℝ) extends Moment 0 1 f where
  L : ℝ≥0
  lip : ∀ z, LipschitzOnWith L (fun s => f s z) (Icc 0 1)

namespace Row

variable {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (d : Row f)

def square : Row (fun s z => f s z*f s z) where
  toMoment := d.toMoment.mul d.toMoment
  L := ⟨2*d.bound*d.L, by have := d.nonneg; positivity⟩
  lip z := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have h := (d.lip z).dist_le_mul _ hs _ ht
    rw [Real.dist_eq]
    change |f s z*f s z-f t z*f t z| ≤ (2*d.bound*d.L)*dist s t
    rw [← sq,← sq,sq_sub_sq,abs_mul]
    rw [Real.dist_eq (f s z)] at h
    exact (mul_le_mul ((abs_add_le _ _).trans ((add_le_add (d.size s hs z)
      (d.size t ht z)).trans_eq (two_mul _).symm)) h (abs_nonneg _)
      (by have := d.nonneg; positivity)).trans_eq (by ring)

theorem mean_lip (μ : Measure Ω) [IsProbabilityMeasure μ] :
    LipschitzOnWith d.L (fun s => ∫ z, f s z ∂μ) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [dist_eq_norm,← integral_sub (d.int hs) (d.int ht)]
  refine (norm_integral_le_of_norm_le_const (C := d.L*dist s t) (ae_of_all _ fun z => ?_)).trans ?_
  · simpa only [dist_eq_norm] using (d.lip z).dist_le_mul _ hs _ ht
  simp

include d in
theorem mean_derivative (ht : t ∈ Ioo (0:ℝ) 1) (hg : Measurable g)
    (h : ∀ᵐ z ∂μ, HasDerivAt (fun s => f s z) (g z) t) :
    HasDerivAt (fun s => ∫ z, f s z ∂μ) (∫ z, g z ∂μ) t := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds ht.1 ht.2)
  have hl : ∀ᵐ z ∂μ, LipschitzOnWith (Real.nnabs d.L) (fun s => f s z) (Metric.ball t ε) :=
    ae_of_all _ fun z => by simpa using (d.lip z).mono he
  have hr : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t ε := Metric.ball_mem_nhds t hε
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (F := f) (F' := g)
    (bound := fun _ => (d.L:ℝ)) hε
    (hr.mono (fun s hs => (d.meas s (he hs)).aestronglyMeasurable))
    (d.int (Ioo_subset_Icc_self ht)) hg.aestronglyMeasurable hl (integrable_const _) h).2

include d in
theorem variance_derivative (ht : t ∈ Ioo (0:ℝ) 1) (hg : Measurable g)
    (h : ∀ᵐ z ∂μ, HasDerivAt (fun s => f s z) (g z) t) :
    HasDerivAt (fun s => ProbabilityTheory.variance (f s) μ)
      (Moment.drift μ (f t) g) t := by
  have hh := d.mean_derivative ht hg h
  have hm := d.meas t (Ioo_subset_Icc_self ht)
  have hx := d.square.mean_derivative (g := fun z => 2*(f t z*g z)) (μ := μ) ht
    (measurable_const.mul (hm.mul hg)) (h.mono fun z hz => by
      convert hz.mul hz using 1
      ring)
  apply (hx.sub (hh.mul hh)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact d.variance_eq hs

end Row

variable {U : I → Ω → ℝ}

theorem raw_derivative (N : ℝ) (a : Kinetic) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : ∀ k, Row (fun s => V s k)) (hm : ∀ k, Measurable (U k))
    (hd : ∀ k, ∀ᵐ z ∂μ, HasDerivAt (fun s => V s k z) (U k z) t) :
    HasDerivAt (fun s => raw μ N a (V s)) (shift μ N (V t) U) t :=
  (((h 0).variance_derivative ht (hm 0) (hd 0)).const_mul N).prodMk
    ((ten_deriv (F := fun u => mean μ (V u)) (H := fun _ => mean μ U)
      (fun k => (h k).mean_derivative ht (hm k) (hd k))).const_add a)

end Critical.LinearFlow.Meter

