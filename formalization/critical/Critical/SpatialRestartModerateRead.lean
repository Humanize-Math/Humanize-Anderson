import Critical.SpatialRestartModerateRelay
import Critical.SpatialKernelRead
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleReadProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

namespace Moderate
variable {D R c : ℝ}

def amplify (x : UnitTorus) (s κ γ : ℝ) (Y : Edge → ℂ) (p : Edge) : ℂ :=
  (Real.exp (-weight s κ γ x p.1 p.2) : ℂ)*Y p

theorem norm_amplify (x : UnitTorus) (s κ γ : ℝ) (Y : Edge → ℂ) (p : Edge) :
    ‖amplify x s κ γ Y p‖ = Real.exp (-weight s κ γ x p.1 p.2)*‖Y p‖ := by
  rw [amplify,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem amplify_cut (hk : 0 ≤ κ) (hg : 0 ≤ γ) (_hC : 0 ≤ C) (hA : 1 ≤ A) (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hR : A ≤ R) (hcost : Real.exp (2*γ*D)*(C*Real.exp (-(c*R))) ≤ d/4) {Y : Tape j → Edge → ℂ}
    (hy : LocalKernel Y s A C c) (hf : ∀ z, Continuous (Y z))
    (hj : j < a.r.k) (hw : Real.sqrt (a.r.t (j+1)) ≤ 2*s)
    (hp : m.padding φ a.i a.r j ≤ A*s) (x : UnitTorus)
    (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ E, Reads Wn φ a x (2*(R+D)*s) E ∧
      (∀ z, Peak (amplify x s κ γ (Y (m.data Wn φ a.i a.r j z))) x s D d → z ∈ E) ∧
      (∀ z ∈ E, Peak (amplify x s κ γ (Y (m.data Wn φ a.i a.r j z))) x s D (d/4)) := by
  let Y' (z : Tape j) := amplify x s κ γ (Y z)
  have hy' (p : Edge) : Measurable (fun z => Y' z p) :=
    measurable_const.mul (hy.meas p)
  have hf' (z : Tape j) : Continuous (Y' z) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (weight_cont s κ γ x).neg)).mul
      (hf z)
  let F := completeAt j x ((R+D)*s)
  have hr := zero_lt_one.trans_le (hA.trans hR)
  have hpos : 0 < (R+D)*s := by positivity
  have he (z : Tape j) (p : Edge) (h : dist p.1 x < D*s) (h' : dist p.2 x < D*s) :
      s^4*|‖Y' z p‖-‖Y' (F z) p‖| ≤ d/4 := by
    have hh : matchOn j z (F z) x ((R+D)*s) := by
      intro l u hu
      exact congrArg (fun f : RegionalNoiseSample (testing ((R+D)*s) x) => f ⟨u,hu⟩)
        (congrFun (completeAt_inside j x hpos z).symm l)
    have h₁ := hy.localize (mul_le_mul_of_nonneg_right hR hs.le)
      (hh.shrink (y := p.1) (by linarith only [h])) p.2
    rw [mul_div_cancel_right₀ _ hs.ne'] at h₁
    have hdist : dist p.1 p.2 / s ≤ 2*D := by
      rw [div_le_iff₀ hs]
      rw [dist_comm p.2 x] at h'
      linarith only [h,h',dist_triangle p.1 x p.2]
    have hscale : Real.exp (-weight s κ γ x p.1 p.2) ≤ Real.exp (2*γ*D) := by
      unfold weight
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hdist hg,
        mul_nonneg hk (div_nonneg (dist_nonneg : 0 ≤ dist x p.1) hs.le)]
    unfold Y'
    rw [norm_amplify,norm_amplify,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),
      mul_left_comm]
    have h₀ : s^4 * |‖Y z p‖-‖Y (F z) p‖| ≤ C*Real.exp (-(c*R)) :=
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)).trans h₁
    exact (mul_le_mul hscale h₀ (by positivity) (Real.exp_pos _).le).trans hcost
  let U := {z : Tape j | Peak (Y' (F z)) x s D (d/2)}
  refine ⟨m.data Wn φ a.i a.r j ⁻¹' U,.inr ⟨j,hj,?_,?_,U,?_,rfl,?_⟩,?_,?_⟩
  · exact hw.trans (mul_le_mul_of_nonneg_right (by linarith only [hA,hR,hD]) hs.le)
  · exact hp.trans (mul_le_mul_of_nonneg_right (by linarith only [hA,hR,hD]) hs.le)
  · exact (peak_measurable Y' hy' hf' x s D (d/2)).preimage
      (completeAt_measurable _ _ _)
  · intro u v huv hu
    have h : F u = F v := by
      apply completeAt_local j x hpos
      funext l
      refine ContinuousMap.ext fun z => huv _ z.val ?_
      rw [mul_assoc]
      exact z.property
    change Peak (Y' (F v)) x s D (d/2)
    rw [← h]
    exact hu
  · rintro z ⟨p,hp,hq,h⟩
    let u := m.data Wn φ a.i a.r j z
    refine ⟨p,hp,hq,?_⟩
    have hv := he u p hp hq
    rw [← abs_of_nonneg (show 0 ≤ s^4 by positivity),← abs_mul,abs_le] at hv
    unfold u at hv
    change d < s^4*‖Y' (m.data Wn φ a.i a.r j z) p‖ at h
    linarith only [h,hd,hv.2]
  · rintro z ⟨p,hp,hq,h⟩
    refine ⟨p,hp,hq,?_⟩
    have hv := he (m.data Wn φ a.i a.r j z) p hp hq
    rw [← abs_of_nonneg (show 0 ≤ s^4 by positivity),← abs_mul,abs_le] at hv
    change d/4 < s^4*‖Y' (m.data Wn φ a.i a.r j z) p‖
    linarith only [h,hv.1]

end Moderate
end Critical.Shield.Spatial.Quartic
