import Critical.JointHighConvergence
import Critical.JointHighInverse
import Critical.JointHighMoving

/-! Any weak limit of the actual centered resolvents gives convergence
of a pair of the smoothed kernel readings, after lifting the endpoints. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass ENNReal NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 165000
set_option maxRecDepth 2000
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set Alarm.Mass.Force
variable {v : ℕ → Look Ω m} {K : ℝ} {ω : ℕ → Space Ω}

def Limits (v : ℕ → Look Ω m) (ω : ℕ → Space Ω) (R : Point.High.Inverse) :=
  Weak (fun n => Real.exp_pos (v n).x) (fun n => (v n).u)
    (fun n => (v n).inverse (ω n)) R

theorem limits (h : ∀ n, (v n).Valid W φ L B J rates e K) (ω : ℕ → Space Ω) :
    ∃ (θ : ℕ → ℕ) (R : Point.High.Inverse), StrictMono θ ∧ ‖R‖ ≤ β⁻¹ ∧
      Limits (v ∘ θ) (ω ∘ θ) R := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let T (n) := realize (Real.exp_pos (v n).x) (v n).u
    (scaled (Real.exp (v n).x) ((v n).inverse (ω n)))
  have ht (n) : ‖T n‖ ≤ β⁻¹ :=
    (realize_le _ _ _).trans ((h n).inverse_bound (ω n)).1
  obtain ⟨θ,R,hθ,hR,hl⟩ := exists_weak_operator_subsequence_real (H := EuclideanRealL2)
    (inv_pos.mpr q.setup.beta).le T ht
  exact ⟨θ,R,hθ,hR,hl⟩

private theorem fixed {R : Point.High.Inverse}
    (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop)
    (hw : Limits v ω R) (y : Coordinates 4) :
    ∃ (p : Point.High.Probe (1/16) 0) (p' : Point.High.Probe (1/16) y),
      Tendsto (fun n => (Real.exp (v n).x)^6*
        (physicalHeatSmoothedKernel (peeling (v n).x) (courseField (v n).a (v n).j (v n).x (ω n))
          (site (Real.exp (v n).x) (v n).u 0,site (Real.exp (v n).x) (v n).u y)).re)
        atTop (𝓝 (Point.High.entry p p' R)) := by
  let w (n) := Real.exp (v n).x
  let V (n) := courseField (v n).a (v n).j (v n).x (ω n)
  obtain ⟨G,hG,hg,ha⟩ := matrices h hl
  have hr (n) : ‖scaled (w n) ((v n).inverse (ω n))‖ ≤ β⁻¹ := ((h n).inverse_bound _).1
  have he (n) : let T := green (matrixHeat (G n) (hG n)) ((w n)^2)
                (v n).inverse (ω n) - T = T * V n * T := by
    dsimp only [inverse,V,w,radiusTime]
    rw [ha,add_sub_cancel_left]
  obtain ⟨p,p',hp⟩ := reading_limit (fun n => Real.exp_pos (v n).x)
    (by norm_num : (0:ℝ) < 1/16) (radii h hl ω) hG hg (fun n => (v n).u)
    (.of_forall hr) hw he 0 y
  refine ⟨p,p',hp.congr fun n => ?_⟩
  have hm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      physicalHeatSmoothedKernel hs (V n) = physicalHeatSmoothedKernel ht (V n) := by
    subst t; rfl
  rw [hm _ (peeling (v n).x) (by unfold radiusTime; ring)]


theorem passage {f : EuclideanRealL2} {R : Point.High.Inverse}
    (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop)
    (hw : Limits v ω R) (hR : ‖R‖ ≤ β⁻¹) (he : Equation f R)
    {y : Coordinates 4}
    (hr : Tendsto (fun n => (v n).distance) atTop (𝓝 (dist 0 y)))
    (hy : Tendsto (fun n => dist (site (Real.exp (v n).x) (v n).u y)
      (v n).v / Real.exp (v n).x) atTop (𝓝 0)) :
    Passage (1/16) β⁻¹ f (fun n => (v n).distance) (fun n => (v n).Y (ω n)) := by
  obtain ⟨p,p',hp⟩ := fixed h hl hw y
  obtain ⟨C,c,hC,hc,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨D,_,hd⟩ := peel_modulus hC
  refine ⟨0,y,p,p',R,hR,he,hr,moving (D := D) hy ?_
    (fun n => (h n).record.preserves_all (h n).level (h n).arc (ω n)) hp⟩
  filter_upwards [hl.eventually hk] with n hn
  obtain ⟨hu,_,ha⟩ := hn rfl (h n).record (h n).level (h n).arc
  exact hd _ hu hc _ (ha _ (by unfold radiusTime; ring) _)

end PointCut.Look
end Critical.Shield.Method
