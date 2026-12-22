import PaperAlignment.KineticDominated
import Critical.AlarmCorrectionTests

/-! Uniform control of the correction applied to weakly convergent tight vectors. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionTightBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


variable {u : ℕ → UnitTorusL2}


structure Tight (w : ℕ → Window) (u : ℕ → UnitTorusL2) (v : H) : Prop where
  period : Tendsto (fun n => (w n).L) atTop atTop
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(w n).view (u n)‖ ≤ C
  reality : ∀ n, unitTorusL2Conjugation (u n) = u n
  weak : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ)
  tight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
    (∫ x in (Metric.closedBall 0 R)ᶜ, (w n).view (u n) x ^ (2 : ℕ)) < ε ^ 2

namespace Tight
variable (a : Tight w u v)
include a

theorem isotropic (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) :
    Tendsto (fun n => (w n).t • freeCorrection 1 (s n) zero_lt_one (hs n) (u n) -
      (w n).view.adjoint (rareEuclideanCorrection hp v)) atTop (𝓝 0) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hm (n) : 0 < 1 / L n ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (w n).lpos)
  have hc (n) : 0 < L n ^ 2 * s n := mul_pos (sq_pos_of_pos (w n).lpos) (hs n)
  have hy : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp a.period).inv_tendsto_atTop
  have hh : Tendsto (fun n => L n ^ 2 * s n) atTop (𝓝 σ) := by
    refine ht.congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm]

  obtain ⟨C,hC,hn⟩ := a.bound
  have he := tendsto_rareCenteredCorrection_of_tight_weak L _ _ hL hm hc hp a.period hy hh
    (fun n => (w n).view (u n)) v hC hn a.weak a.tight
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz := (tendsto_iff_norm_sub_tendsto_zero.mp he)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hz
  rw [(w n).corr_lift (hs n) (a.reality n),← map_sub]
  exact (w n).lift_norm _

end Tight

namespace Transfer
theorem free_full (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (f : H) :
    Tendsto (fun n => (w n).t • freeCorrection 1 (s n) zero_lt_one (hs n)
      ((w n).view.adjoint f) - (w n).view.adjoint (rareEuclideanCorrection hp f)) atTop (𝓝 0) := by
  let F n := correctionProfile (timeRatio (w n) (hs n))
  have hf : Tendsto F atTop (𝓝 (correctionProfile ⟨σ,hp⟩)) :=
    (correctionProfile.continuous.tendsto _).comp (curve_limit w hs hp ht)
  have he (k : RareWeakPDETest) :
      Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint k.asLp) -
        (w n).view.adjoint (rareEuclideanCorrection hp k.asLp)) atTop (𝓝 0) := by
    simp only [F,free_apply]
    exact Window.free_strong hw hs hp ht k
  have hz := extend_profile w hf _ he f
  simp only [F,free_apply] at hz
  exact hz
end Transfer
end Critical.Modes.Anisotropic
