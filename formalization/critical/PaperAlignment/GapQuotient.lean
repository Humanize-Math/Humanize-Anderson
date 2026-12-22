import PaperAlignment.GapSlope

/-! Mixed scaled derivatives on the two endpoint tori. Directions are
additive torus lines moving each endpoint by at most w per unit time. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

abbrev Pair := UnitTorus × UnitTorus

structure Axis (w : ℝ) where
  shift : ℝ →+ Pair
  fst : ∀ t, dist (shift t).1 0 ≤ w*|t|
  snd : ∀ t, dist (shift t).2 0 ≤ w*|t|

variable {w : ℝ} {F : Pair → ℂ} {n : ℕ} {C : ℝ}

def diff (u : Axis w) (t : ℝ) (F : Pair → ℂ) (p : Pair) :=
  t⁻¹ • (F (u.shift t+p)-F p)

def Bounds (w : ℝ) : ℕ → (Pair → ℂ) → ℝ → Prop
  | 0, F, C => ∀ p, ‖F p‖ ≤ C
  | n+1, F, C => ∀ u : Axis w, ∀ t, |t| ≤ 1 → Bounds w n (diff u t F) C

theorem Bounds.limit {Y : ℝ → Pair → ℂ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), Bounds w n (Y t) C)
    (hy : ∀ p, Tendsto (fun t => Y t p) (𝓝[≠] 0) (𝓝 (F p))) :
    Bounds w n F C := by
  induction n generalizing Y F with
  | zero => exact fun p => le_of_tendsto (hy p).norm (h.mono fun t ht => ht p)
  | succ n ih =>
    intro u s hs
    apply ih (Y := fun t => diff u s (Y t)) (h.mono fun t ht => ht u s hs)
    exact fun p => ((hy (u.shift s+p)).sub (hy p)).const_smul _

def line (u : Axis w) (F : Pair → ℂ) (p : Pair) (s : ℝ) := F (u.shift s+p)

def partialD (u : Axis w) (F : Pair → ℂ) (p : Pair) := deriv (line u F p) 0

def SmoothBounds (w : ℝ) (F : Pair → ℂ) (B : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ B n ∧ Bounds w n F (B n)

variable {B : ℕ → ℝ}

theorem line_quot (u : Axis w) (F : Pair → ℂ) (p : Pair) (x h : ℝ) :
    quot (line u F p) x h = diff u h F (u.shift x+p) := by
  simp only [quot,line,diff,map_add,add_assoc]
  rw [add_left_comm]

theorem SmoothBounds.line_diff (hf : SmoothBounds w F B) (u : Axis w) (p : Pair) :
    Differentiable ℝ (line u F p) := by
  refine slope_limit (hf 0).1 (hf 1).1 (hf 2).1
    (fun x => (hf 0).2 (u.shift x+p)) (fun x h hh => ?_) (fun x h hh t ht => ?_)
  · rw [line_quot]
    exact (hf 1).2 u h hh _
  · rw [line_quot,line_quot,map_add,add_assoc,add_left_comm]
    exact (hf 2).2 u h hh u t ht _

theorem SmoothBounds.partial (hf : SmoothBounds w F B) (u : Axis w) :
    SmoothBounds w (partialD u F) (fun n => B (n+1)) := by
  intro n
  refine ⟨(hf (n+1)).1,Bounds.limit (Y := fun t => diff u t F) ?_ ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)]
      with t ht
    exact (hf (n+1)).2 u t (by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp ht).le)
  · intro p
    have hh := ((hf.line_diff u p) 0).hasDerivAt.tendsto_slope_zero
    change Tendsto (quot (line u F p) 0) _ _ at hh
    simpa only [partialD,funext fun h => line_quot u F p 0 h,map_zero,zero_add] using hh

theorem SmoothBounds.derivative (hf : SmoothBounds w F B) (u : Axis w) (p : Pair) (x : ℝ) :
    HasDerivAt (line u F p) (partialD u F (u.shift x+p)) x := by
  have hh := ((hf.line_diff u (u.shift x+p)) 0).hasDerivAt.tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  change Tendsto (quot (line u F (u.shift x+p)) 0) _ _ at hh
  change Tendsto (quot (line u F p) x) _ _
  simpa only [partialD,funext fun h => line_quot u F (u.shift x+p) 0 h,
    funext fun h => line_quot u F p x h,map_zero,zero_add] using hh

end Critical.Shield.Endpoint