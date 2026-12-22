import Critical.FastKinetic
import Critical.FastCovariance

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

theorem cosine_deriv (h : ∀ k, HasDerivAt (fun s => F s k) (H t k) t) (i j : Fin 4) :
    HasDerivAt (fun s => cosine (F s) i j) (cosine (H t) i j) t :=
  ((h 0).sub (((h (direction i j)).add (h (-direction i j))).div_const 2)).div_const _

theorem ten_deriv (h : ∀ k, HasDerivAt (fun s => F s k) (H t k) t) :
    HasDerivAt (fun s => ten (F s)) (ten (H t)) t := by
  apply hasDerivAt_pi.mpr
  intro k
  let i := (Trajectory.Body.locate k).choose
  let j := (Trajectory.Body.locate k).choose_spec.choose
  change HasDerivAt (fun s => extract (cosine (F s)) i j) (extract (cosine (H t)) i j) _
  by_cases he : i = j
  · simp only [extract,if_pos he]
    exact cosine_deriv h i i
  · simp only [extract,if_neg he]
    exact (((cosine_deriv h i j).sub (cosine_deriv h i i)).sub
      (cosine_deriv h j j)).div_const 2

theorem ten_cont (h : ∀ k, ContinuousOn (fun s => F s k) (Icc 0 1)) :
    ContinuousOn (fun s => ten (F s)) (Icc 0 1) := by
  have hh (i j : Fin 4) : ContinuousOn (fun s => cosine (F s) i j) (Icc 0 1) :=
    ((h 0).sub (((h (direction i j)).add (h (-direction i j))).div_const 2)).div_const _
  apply continuousOn_pi.mpr
  intro k
  simp only [ten,extract]
  split
  · exact hh _ _
  exact (((hh _ _).sub (hh _ _)).sub (hh _ _)).div_const _

theorem difference {u v : ℝ → Kinetic}
    (hu : ContinuousOn u (Icc 0 1))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt u (v t) t)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ‖v t‖ ≤ B) :
    ‖u 1-u 0‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonempty]
  intro k
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact endpoint (continuousOn_pi.mp hu k) (g := fun s => v s k)
    (fun s hs => hasDerivAt_pi.mp (hv s hs) k)
    (fun s hs => (norm_le_pi_norm (v s) k).trans (h s hs))

def mean (μ : Measure Ω) (V : I → Ω → ℝ) (k : I) := ∫ z, V k z ∂μ

def raw (μ : Measure Ω) (N : ℝ) (x : Kinetic) (V : I → Ω → ℝ) : Fast :=
  (N*ProbabilityTheory.variance (V 0) μ, x+ten (mean μ V))

def shift (μ : Measure Ω) (N : ℝ) (V T : I → Ω → ℝ) : Fast :=
  (N*Moment.drift μ (V 0) (T 0), ten (mean μ T))

def line (a : Kinetic) (s : ℝ) := (1-s) • a

theorem line_derivative (a : Kinetic) (t : ℝ) : HasDerivAt (line a) (-a) t := by
  simpa only [line,neg_smul,one_smul] using (((hasDerivAt_id' t).const_sub 1).smul_const a)

variable (μ) (v : ∀ k, Moment 0 1 (fun s => V s k)) (x : ∀ k, Moment 0 1 (fun s => X s k))
  (hd : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k z, HasDerivAt (fun r => V r k z) (X s k z) s)

include v x hd in
theorem kinetic_change
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ‖-a + ten (mean μ (X s))‖ ≤ B) :
    ‖(raw μ N 0 (V 1)).2 - (raw μ N a (V 0)).2‖ ≤ B := by
  let Z := fun t => line a t + ten (mean μ (V t))
  have hl : ContinuousOn (line a) (Icc 0 1) :=
    fun t _ => (line_derivative a t).continuousAt.continuousWithinAt
  have hc : ContinuousOn Z (Icc 0 1) :=
    hl.add (ten_cont (F := fun u => mean μ (V u)) (fun k => (v k).mean_cont))
  have hh : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt Z (-a+ten (mean μ (X s))) s := by
    intro s hs
    exact (line_derivative a s).add (ten_deriv (F := fun u => mean μ (V u))
      (H := fun u => mean μ (X u)) (fun k =>
        (v k).mean_deriv (x k) (fun u hu => hd u hu k) hs))
  simpa only [Z,raw,line,sub_self,sub_zero,zero_smul,one_smul] using
    difference hc (v := fun s => -a+ten (mean μ (X s))) hh h

include v x hd in
theorem kinetic_mixed
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ‖ten (mean μ (X s))‖ ≤ B) :
    ‖ten (mean μ (V 1)) - ten (mean μ (V 0))‖ ≤ B := by
  apply difference (u := fun s => ten (mean μ (V s))) (v := fun s => ten (mean μ (X s)))
    (ten_cont (F := fun u => mean μ (V u)) (fun k => (v k).mean_cont)) _ h
  intro s hs
  exact ten_deriv (F := fun u => mean μ (V u)) (H := fun u => mean μ (X u))
    (fun k => (v k).mean_deriv (x k) (fun u hu => hd u hu k) hs)

end Critical.LinearFlow.Meter

