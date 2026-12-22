import Critical.JointHighSplit
import Critical.AlarmMaskWeak

/-! The displacement of the test is uniformly bounded. Its weak
limit is zero once the earlier quadratic tests vanish at the earlier
normalization. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω)

theorem lifted_norm (k : RareWeakPDETest) (p : ℕ × ℕ) :
    ‖a.lifted ω k p‖ ≤ Medium.ceiling (1/8) (10*q.setup.δ) * ‖k.asLp‖ := by
  let η := 10*q.setup.δ
  have hd : 0 < η := mul_pos (by norm_num) q.setup.pos
  have hu : 0 < (1:ℝ)/8 := by norm_num
  obtain ⟨G,hG,hk,_⟩ := (a.valid p.2).record.origin.reference ((v p.2).prev p.1)
  let r := a.medium ω p
  let w := (v p.2).window (ω p.2)
  exact (r.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd hu
    (a.prior _ _) (w.view.adjoint k.asLp)).trans
      (mul_le_mul_of_nonneg_left (w.lift_norm _) (Medium.ceiling_nonneg hu hd))

theorem moved_zero (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (k : RareWeakPDETest) (f : EuclideanRealL2) :
    Tendsto (a.moved ω k f) rareIteratedLimit (𝓝 0) := by
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => 0) ?_ tendsto_const_nhds
  intro d
  let C := Medium.ceiling (1/8) (10*q.setup.δ) * ‖k.asLp‖
  have hh := (a.eliminate hz d f).norm.const_mul C
  rw [norm_zero,mul_zero] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hh)
  exact (norm_inner_le_norm (𝕜 := ℝ) (a.lifted ω k (d,n)) _).trans
    (mul_le_mul_of_nonneg_right (a.lifted_norm ω k _) (norm_nonneg _))

theorem drift_bound (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in rareIteratedLimit, ‖a.drift ω k p‖ ≤ C := by
  let D := Medium.ceiling (1/8) (10*q.setup.δ)
  have hD : 0 ≤ D := Medium.ceiling_nonneg (by norm_num) (mul_pos (by norm_num) q.setup.pos)
  refine ⟨D*‖k.asLp‖ + ‖k.asLp‖,by positivity,.of_forall fun p => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (a.lifted_norm ω k p)
    (((a.testing ω).contract _ _).trans (((v p.2).window (ω p.2)).lift_norm _)))

def scaled (k g : RareWeakPDETest) (p : ℕ × ℕ) :=
  (v p.2).pastTime p.1 * (⟪(a.testing ω).test k p,
    (a.medium ω p).effective ((a.testing ω).test g p)⟫_ℂ).re

def Vanishes : Prop :=
  ∀ k g, Tendsto (a.scaled ω k g) rareIteratedLimit (𝓝 0)

theorem weak_drift (hs : a.Vanishes ω) (k g : RareWeakPDETest) :
    Tendsto (fun p => ⟪a.drift ω k p,((v p.2).window (ω p.2)).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := a.drift_bound ω k
  let r := a.testing ω
  let E := TestingScale.energy g
  have ht := ((r.small.mul_const E).const_mul (4+r.α)).const_mul C
  rw [zero_mul,mul_zero,mul_zero] at ht
  apply (hs k g).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((hb.and (iterated_second.eventually (r.ready g))).mono ?_) ht
  intro p h
  obtain ⟨h₀,u,hu,_,_,hD⟩ := h
  obtain ⟨G,hG,hk,_⟩ := (a.valid p.2).record.origin.reference ((v p.2).prev p.1)
  let m₀ := a.medium ω p
  have hl := m₀.displacement r.nonnegative hG (hk.trans (matrixKinetic_eq_heat hG))
    (r.test k p) u
  have ha := r.nonnegative
  have he : (a.testing ω).test g p = terminalSmoothing r.α ((v p.2).pastTime p.1)
      r.nonnegative m₀.step.pos u := by
    rw [hu]
    rfl
  rw [dist_comm,dist_eq_norm,scaled,he,← hu]
  refine hl.trans (mul_le_mul h₀ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg m₀.step.pos.le (norm_nonneg _))) hC)
  let w := (v p.2).window (ω p.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (div_pos m₀.step.pos w.pos).le)
  rw [← mul_assoc,div_mul_cancel₀ _ w.pos.ne']
  exact le_rfl

end Journey
end PointCut.Look
end Critical.Shield.Method
