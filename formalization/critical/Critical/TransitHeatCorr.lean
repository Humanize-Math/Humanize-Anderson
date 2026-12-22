import Critical.TransitHeatLift
import Critical.DecayExpKernel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatCorrInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ" => (volume : Measure UnitTorus)

private theorem norm_mean (f : UnitTorusL2) : (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ := by
  let a := ∫ y, ‖f y‖ ∂μ
  have hi := ((Lp.memLp f).integrable (by norm_num)).norm
  have hj : Integrable (fun y => ‖f y‖^2) μ :=
    (Lp.memLp f).integrable_norm_pow (p := 2) (by decide)
  have he := integral_mono (hi.const_mul (2*a)) (hj.add (integrable_const (a^2)))
    (show (fun y => 2*a*‖f y‖) ≤ fun y => ‖f y‖^2 + a^2 from
      fun y => by dsimp only; nlinarith only [sq_nonneg (‖f y‖-a)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hj (integrable_const (a^2)),
    complexL2_integral_norm_sq,integral_const] at he
  simp only [Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change 2*a*a ≤ _ at he
  change a^2 ≤ _
  linarith

theorem trim {x : UnitTorus} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {u : UnitTorusL2}
    (hu : ∀ᵐ y ∂μ, R ≤ dist y x → ‖u y‖ ≤ M) :
    CloseTo x (2*R) M u := by
  let C := LocalAverage.restrict x R
  refine ⟨C u,?_,?_⟩
  · filter_upwards [(LocalAverage.support x hR).2 u] with y hy
    exact hy.2
  have hd : ∀ᵐ y ∂μ, ‖(u - C u) y‖ ≤ M := by
    filter_upwards [hu,LocalAverage.acts x R u,Lp.coeFn_sub u (C u)] with y hy h he
    rw [he,Pi.sub_apply,h,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (LocalAverage.cutoff_range _ _ _).2)]
    rcases lt_or_ge (dist y x) R with hk|hk
    · rw [LocalAverage.cutoff_on _ hR y hk,sub_self,zero_mul]
      exact hM
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (LocalAverage.cutoff_range _ _ _).1)).trans
      (hy hk)
  apply le_of_sq_le_sq _ hM
  rw [← complexL2_integral_norm_sq]
  have hi : Integrable (fun y => ‖(u-C u) y‖^2) μ :=
    (Lp.memLp (u-C u)).integrable_norm_pow (p := 2) (by decide)
  exact (integral_mono_ae hi (integrable_const (M^2))
    (hd.mono fun _ hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)).trans_eq (by simp)

open Decay.MatrixLine
def corrLoss (B γ R r : ℝ) := (B/r^6) * Real.exp (-γ*(R/r))

theorem corr_close :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {r : ℝ}, 0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ {x : UnitTorus} {R : ℝ}, 0 < R →
      ∀ {u : UnitTorusL2}, Confined x R u →
        CloseTo x (4*R) (corrLoss B γ R r * ‖u‖) (Screen.corr (matrixHeat G hG) (r^2) u) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := exponential
  refine ⟨B,γ,hB,hγ,?_⟩
  intro G hG r hr hu hπ x R hR u hsup
  have hp := sq_pos_of_pos hr
  have hL : 0 ≤ corrLoss B γ R r := by unfold corrLoss; positivity
  rw [show 4*R=2*(2*R) by ring,operator_eq hG hp]
  refine trim (by positivity) (by positivity) ?_
  filter_upwards [boundedIntegralKernelOperator_coe (measurable_convolution hG hp)
    (tsum_nonneg fun k => (correctionSymbol_pos hp (positive hG k)).le)
    (convolution_norm_le hG hp) u] with y hy
  intro hd
  rw [hy,boundedIntegralKernelFn]
  have hi := ((Lp.memLp u).integrable (by norm_num)).norm
  refine (norm_integral_le_of_norm_le (hi.const_mul (corrLoss B γ R r)) ?_).trans ?_
  · filter_upwards [hsup] with p hp'
    rw [norm_mul]
    rcases lt_or_ge R (dist p x) with h'|h'
    · rw [hp' h',norm_zero,mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right ((h hG hr hu hπ y p).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith only [hd,h',dist_triangle y p x]) hr.le) hγ.le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_mean _) hL

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
