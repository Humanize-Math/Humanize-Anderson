import Critical.Rolling
import Critical.RollingTest

/-! Continuity of the clipped random potential on one strip.
A countable parameter set suffices here, even though no simultaneous
choice of versions of all the original fields was imposed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

variable (M : ℝ → ℝ) (f : ℝ → State) (hM : ContinuousOn M D) (hf : ContinuousOn f D)
  (hl : ∀ t ∈ D, N ≤ M t) (hu : ∀ t ∈ D, M t ≤ (⌊N⌋₊:ℝ)+1)
  (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t))

theorem moving_values (t : ℝ)
    (h : Trajectory.Body.Inside (M t) (f t)) (hle : N ≤ M t) :
    let p := s.rollingPoint (M t) (f t)
    p.c = (f t).1 ∧ p.g = (f t).2.1 ∧ p.G = G (f t) := by
  apply Trajectory.Body.values
  rwa [max_eq_right hle]

def path (hf : ContinuousOn f D) (hl : ∀ t ∈ D, N ≤ M t)
    (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t)) : VaryMatrix.Path D where
  G t := (s.rollingPoint (M t) (f t)).G
  cube t := matrixCube_of_upper (s.rollingPoint (M t) (f t)).symm
    (s.rollingPoint (M t) (f t)).cube
  cont i j := ((continuous_G i j).comp_continuousOn hf).congr (by
    intro t ht
    exact congrArg (fun A : KineticMatrix => A i j) (s.moving_values M f t
      (hs t ht).toInside (hl t ht)).2.2)

private theorem clipped_field {i : ℝ → Cutoff} {c : ℝ → ℝ} {ξ : ℝ → FieldSample}
    (B : ℝ) (he : ContinuousOn (fun t => (i t).ε) D)
    (hc : ContinuousOn c D) (hg : ContinuousOn (fun x => coupling (i x).strength (i x).ε) D)
    (hξ : ContinuousOn ξ D) :
    ContinuousOn (fun x => -initialEffectivePotential B (i x).strength (i x).ε
      (c x-1) (ξ x)) D := by
  let F (x : ℝ) := clampedPotential B (i x).strength (i x).ε (ξ x)
  have hf : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hu := continuousOn_iff_continuous_restrict.mp hg
    have hv := continuousOn_iff_continuous_restrict.mp hξ
    have hr := continuousOn_iff_continuous_restrict.mp he
    have hr' : Continuous (fun p : D × UnitTorus => (i p.1).ε^2) :=
      (hr.comp continuous_fst).pow 2
    have hp (p : D × UnitTorus) : (i p.1).ε^2 ≠ 0 :=
      (sq_pos_of_pos (i p.1).positive).ne'
    have hw : Continuous (fun p : D × UnitTorus => ξ p.1 p.2) :=
      continuous_eval.comp ((hv.comp continuous_fst).prodMk continuous_snd)
    exact Complex.continuous_ofReal.comp ((continuous_const.div hr' hp).max
      ((continuous_const.div hr' hp).min
        ((hu.comp continuous_fst).mul (Complex.continuous_re.comp hw))))
  have hk : ContinuousOn (fun x => ContinuousMap.const UnitTorus ((c x-1:ℝ):ℂ)) D := by
    rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Complex.continuous_ofReal.comp
      (((continuousOn_iff_continuous_restrict.mp hc).comp continuous_fst).sub continuous_const)
  exact (torusMultiplicationCLM.continuous.comp_continuousOn (hf.sub hk)).neg

include hM hf hl hu hs in
theorem rolling_seed (hd : D.Countable) :
    ∀ᵐ z ∂supply P, ContinuousOn (fun t => (s.baseAt (M t) (f t)).V z) D := by
  let i (t) := (s.rollingPoint (M t) (f t)).i
  let c (t) := (s.rollingPoint (M t) (f t)).c
  have heq (t) (ht : t ∈ D) : (i t).ε = Real.exp (-(M t)) := by
    unfold i rollingPoint
    rw [record_scale,max_eq_right (hl t ht)]
  have he : ContinuousOn (fun t => (i t).ε) D :=
    (Real.continuous_exp.comp_continuousOn hM.neg).congr heq
  have hc : ContinuousOn c D :=
    hf.fst.congr (fun t ht => (s.moving_values M f t (hs t ht).toInside (hl t ht)).1)
  have hg : ContinuousOn (fun t => coupling (i t).strength (i t).ε) D :=
    hf.snd.fst.congr (fun t ht => (s.moving_values M f t (hs t ht).toInside (hl t ht)).2.1)
  let a := Real.exp (-((⌊N⌋₊:ℝ)+1))
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hr (t) (ht : t ∈ D) : (i t).ε ∈ RollingNoise.Range a :=
    ⟨(Real.exp_le_exp.mpr (neg_le_neg (hu _ ht))).trans_eq (heq t ht).symm,(i t).small.le⟩
  have hx : ∀ᵐ z ∂supply P, ContinuousOn
      (fun t => φ.sample (Seed.copy W 0) (i t).ε z.1) D :=
    Measure.quasiMeasurePreserving_fst.ae
      (RollingNoise.sample_cont φ ha (Seed.copy W 0) ha' hd he hr)
  filter_upwards [hx] with z hz
  have hξ : ContinuousOn (fun t => Resampling.field φ (Seed.copy W 0) (i t) z) D :=
    (hz.sub continuousOn_const).add continuousOn_const
  exact clipped_field B he hc hg hξ

end Gauge
end Critical.Shield.Method.Vary
