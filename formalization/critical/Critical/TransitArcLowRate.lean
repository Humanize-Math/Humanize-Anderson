import Critical.TransitArcCoordinate
import Critical.FastRows

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D Trajectory
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N C D E ε : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V W : Grid 4 → Ω → ℝ} {F : Y → Grid 4 → Ω → ℝ} {x v : Y}

structure LowChange (μ : Measure Ω) (N : ℝ) (V W : Grid 4 → Ω → ℝ) (ε : ℝ) : Prop where
  variance : N*|ProbabilityTheory.variance (V 0) μ - ProbabilityTheory.variance (W 0) μ| ≤ ε
  kinetic : ∀ i j, |cosine (mean μ V - mean μ W) i j| ≤ ε/2

theorem LowChange.dist_raw (h : LowChange μ N V W ε) (hn : 0 < N) :
    dist (raw μ N 0 V) (raw μ N 0 W) ≤ ε := by
  rw [Prod.dist_eq,raw,raw]
  simp only [zero_add]
  refine max_le ?_ ?_
  · rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hn]
    exact h.variance
  have he : ten (mean μ V) - ten (mean μ W) = ten (mean μ V - mean μ W) :=
    sub_eq_iff_eq_add.mpr (by rw [← ten_add,sub_add_cancel])
  rw [dist_eq_norm,he]
  exact ten_bound _ h.kinetic

theorem LowChange.dist_scaled (h : LowChange μ N V W ε) (hn : 0 < N)
    (hc : Control D C) (hv : raw μ N 0 V ∈ box D) (hw : raw μ N 0 W ∈ box D) :
    dist (scaleReading N (raw μ N 0 V)) (scaleReading N (raw μ N 0 W)) ≤ N*C*ε :=
  (hc.reading_dist hn hv hw).trans
    (mul_le_mul_of_nonneg_left (h.dist_raw hn) (mul_nonneg hn.le (zero_le_one.trans hc.large)))

def LowRate (μ : Measure Ω) (N : ℝ) (F : Y → Grid 4 → Ω → ℝ) (x v : Y) (ε : ℝ) : Prop :=
  ∀ r > ε, ∀ᶠ h in 𝓝[>] (0:ℝ), LowChange μ N (F (x+h • v)) (F x) (r*h)

theorem LowRate.ray (h : LowRate μ N F x v ε) (hn : 0 < N) :
    Ray (fun z => raw μ N 0 (F z)) x v ε := by
  intro r hr
  exact (h r hr).mono fun _ he => he.dist_raw hn

theorem LowRate.scale (h : LowRate μ N F x v ε) (hn : 0 < N)
    (hc : Control D C) (hf : NearLip (fun z => raw μ N 0 (F z)) x)
    (hi : raw μ N 0 (F x) ∈ interior (box D)) (he : N*C*ε ≤ E) :
    Ray (fun z => scaleReading N (raw μ N 0 (F z))) x v E :=
  hc.reading_ray hn hf hi (h.ray hn) he

end Critical.LinearFlow.Meter
