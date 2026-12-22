import PaperAlignment.ShapeHighPeel

/-! Compactness and the passage to the weak equation along a sequence
whose mollifiers can change at every record. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighInverseN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K : ℝ}

variable {v : ℕ → Look Ω m}

theorem vary_radii (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop) (ω : ℕ → Space Ω) :
    Tendsto (fun n => Real.exp (v n).x) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (Real.exp_pos _).le)
    (fun n => ((h n).inverse_bound (ω n)).2) ?_
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr q.setup.beta))

theorem vary_matrices (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop) :
    ∃ (G : ℕ → KineticMatrix) (hG : ∀ n, matrixCube (G n) (1/8)),
      Tendsto G atTop (𝓝 1) ∧ ∀ n, (v n).a.a = matrixHeat (G n) (hG n) := by
  choose G hG h using fun n => (h n).record.matrix
  refine ⟨G,hG,?_,fun n => (h n).2.1⟩
  have ht : Tendsto (fun n => 1/Real.sqrt (v n).N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
  change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).1 i j) ht

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass ENNReal NNReal InnerProductSpace
local instance instShapeHighPassageN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 165000
set_option maxRecDepth 2000
local instance instShapeHighPassageN2 : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance instShapeHighPassageN3 : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set Alarm.Mass.Force
variable {v : ℕ → Look Ω m} {K : ℝ} {ω : ℕ → Space Ω}


theorem vary_limits (h : ∀ n, (v n).Valid W (χ n) L B J rates e K) (ω : ℕ → Space Ω) :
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
    (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop)
    (hw : Limits v ω R) (y : Coordinates 4) :
    ∃ (p : Point.High.Probe (1/16) 0) (p' : Point.High.Probe (1/16) y),
      Tendsto (fun n => (Real.exp (v n).x)^6*
        (physicalHeatSmoothedKernel (peeling (v n).x) (courseField (v n).a (v n).j (v n).x (ω n))
          (site (Real.exp (v n).x) (v n).u 0,site (Real.exp (v n).x) (v n).u y)).re)
        atTop (𝓝 (Point.High.entry p p' R)) := by
  let w (n) := Real.exp (v n).x
  let V (n) := courseField (v n).a (v n).j (v n).x (ω n)
  obtain ⟨G,hG,hg,ha⟩ := vary_matrices h hl
  have hr (n) : ‖scaled (w n) ((v n).inverse (ω n))‖ ≤ β⁻¹ := ((h n).inverse_bound _).1
  have he (n) : let T := green (matrixHeat (G n) (hG n)) ((w n)^2)
                (v n).inverse (ω n) - T = T * V n * T := by
    dsimp only [inverse,V,w,radiusTime]
    rw [ha,add_sub_cancel_left]
  obtain ⟨p,p',hp⟩ := reading_limit (fun n => Real.exp_pos (v n).x)
    (by norm_num : (0:ℝ) < 1/16) (vary_radii h hl ω) hG hg (fun n => (v n).u)
    (.of_forall hr) hw he 0 y
  refine ⟨p,p',hp.congr fun n => ?_⟩
  have hm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      physicalHeatSmoothedKernel hs (V n) = physicalHeatSmoothedKernel ht (V n) := by
    subst t; rfl
  rw [hm _ (peeling (v n).x) (by unfold radiusTime; ring)]


theorem vary_passage {f : EuclideanRealL2} {R : Point.High.Inverse}
    (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop)
    (hw : Limits v ω R) (hR : ‖R‖ ≤ β⁻¹) (he : Equation f R)
    {y : Coordinates 4}
    (hr : Tendsto (fun n => (v n).distance) atTop (𝓝 (dist 0 y)))
    (hy : Tendsto (fun n => dist (site (Real.exp (v n).x) (v n).u y)
      (v n).v / Real.exp (v n).x) atTop (𝓝 0)) :
    Passage (1/16) β⁻¹ f (fun n => (v n).distance) (fun n => (v n).Y (ω n)) := by
  obtain ⟨p,p',hp⟩ := fixed h hl hw y
  obtain ⟨C,c,hC,hc,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨D,_,hd⟩ := peel_modulus hC
  refine ⟨0,y,p,p',R,hR,he,hr,moving (D := D) hy ?_
    (fun n => (h n).record.preserves_all (h n).level (h n).arc (ω n)) hp⟩
  filter_upwards [hl.eventually hk] with n hn
  obtain ⟨hu,_,ha⟩ := hn rfl (h n).record (h n).level (h n).arc
  exact hd _ hu hc _ (ha _ (by unfold radiusTime; ring) _)

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighProfilesN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Point.High Set

variable {v : ℕ → Look Ω m} {K t V : ℝ} {ω : ℕ → Space Ω}


theorem vary_reached (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : Tendsto (fun n => (v n).z) atTop (𝓝 t)) (ht : 0 < t)
    {s : Point.High.Tests (supply P) (fun n => (v n).N) V (e.c*t^2)}
    (he : Equations v s) :
    Reached s (1/16) β⁻¹ (fun n => (v n).z)
      (fun n => (v n).distance) (fun n => (v n).Y) := by
  intro ρ ω f hρ hf _
  let M := K*(1+|Real.log t|)+1
  have hd : ∀ᶠ n in atTop, (v (ρ n)).distance ≤ M := by
    have hh := ((hz.log ht.ne').abs.const_add 1).const_mul K
    filter_upwards [(hh.comp hρ.mono.tendsto_atTop).eventually
      (gt_mem_nhds (show K*(1+|Real.log t|) < M by unfold M; linarith))] with i hi
    exact (hv _).near.trans hi.le
  obtain ⟨σ,y,hσ,hr,hy⟩ := lifts (fun n => Real.exp_pos (v (ρ n)).x)
    (fun n => (v (ρ n)).u) (fun n => (v (ρ n)).v) hd
  obtain ⟨ξ,R,hξ,hR,hl⟩ := Look.vary_limits (χ := χ ∘ ρ ∘ σ) (v := v ∘ ρ ∘ σ) (fun n => hv (ρ (σ n))) (ω ∘ σ)
  let θ := σ ∘ ξ
  have hθ : StrictMono θ := hσ.comp hξ
  have hh : Selected s (ρ ∘ θ) (ω ∘ θ) f :=
    ⟨hρ.mono.comp hθ,hρ.small,fun i => (hρ.limit i).comp hθ.tendsto_atTop,
      fun i => hθ.tendsto_atTop.eventually (hρ.avoid i)⟩
  have hE := he _ _ _ hh hf R hl
  refine ⟨θ,hθ,?_⟩
  exact Look.vary_passage (χ := χ ∘ ρ ∘ θ) (v := v ∘ ρ ∘ θ) (ω := ω ∘ θ) (fun n => hv _)
    (hN.comp (hρ.mono.comp hθ).tendsto_atTop) hl hR hE
    (hr.comp hξ.tendsto_atTop) (hy.comp hξ.tendsto_atTop)


end PointCut
end Critical.Shield.Method
end
