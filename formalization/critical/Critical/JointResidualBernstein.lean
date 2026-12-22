import Critical.JointResidualCost
import Critical.JointOffCells
import FixedMass.NonlinearBernsteinColourCount

/-! Localized centered cells for moderate deviations. The palette and
localization error both depend on the chosen height. -/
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
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {N b z C J f : ℝ} {k r : ℕ} {X : Z → ℝ}

structure CellsAt (μ : Measure Z) (N b z C : ℝ) (k r : ℕ) (X : Z → ℝ) where
  colors : ℕ
  count : (colors:ℝ) ≤ C*logMass b z^4
  size : Fin colors → ℕ
  cell : ∀ i, Fin (size i) → Z → ℝ
  measurable : ∀ i j, Measurable (cell i j)
  indep : ∀ i, iIndepFun (cell i) μ
  pow : ∀ i j (p : ℕ), Integrable (fun ω => |cell i j ω|^p) μ
  mom : ∀ i j (p : ℕ), (∫ ω, |cell i j ω|^p ∂μ) ≤
    (C*(1+Real.log N)^k/N+(C/N)*p)^p
  w : ∀ i, Fin (size i) → ℝ
  weight : ∀ i j, |w i j| ≤ C
  quadratic : ∀ i, b^4*(∑ j, w i j ^ 2) ≤ C
  localized : ∀ᵐ ω ∂μ, |X ω/(1+|Real.log z|)^r -
    ∑ i, ∑ j, b^2*w i j*(cell i j ω - ∫ v, cell i j v ∂μ)| ≤ C*z^2*b^3

private theorem threshold_at {n T : ℝ} (hc : 0 < C) (hj : 0 < J)
    (hb : 0 < b) (ht : 0 ≤ T) (hz : 0 < z) (hn : n ≤ C*logMass b z^4) :
    n*(Colored.first C J*(z/Real.sqrt N)*T + Colored.last C J*z^2*b^2) + C*z^2*b^3 ≤
      nonlinearIncrementThreshold (Colored.coeff C J) T N z b := by
  have ha : 0 ≤ Colored.first C J := by unfold Colored.first; positivity
  have h₀ : 0 ≤ Colored.last C J := by unfold Colored.last; positivity
  have h₁ : C*Colored.first C J ≤ Colored.coeff C J := by unfold Colored.coeff; nlinarith
  have h₂ : C*Colored.last C J ≤ Colored.coeff C J := by unfold Colored.coeff; nlinarith
  have h₃ : C ≤ Colored.coeff C J := by
    unfold Colored.coeff; exact le_add_of_nonneg_left (by positivity)
  have f := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ logMass b z^4*(z/Real.sqrt N)*T by positivity)
  have g := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ logMass b z^4*z^2*b^2 by positivity)
  have h := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ z^2*b^3)
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hn (by positivity :
    0 ≤ Colored.first C J*(z/Real.sqrt N)*T + Colored.last C J*z^2*b^2)) _).trans ?_
  unfold nonlinearIncrementThreshold
  unfold logMass at f g ⊢
  linarith only [f,g,h]

theorem cells_tail (hc : 0 < C) (hj : 0 < J) (hf : 0 < f) :
    ∀ᶠ N in atTop, ∀ {z b : ℝ}, roughThreshold f N 4 ≤ z → z ≤ 1 → 0 < b →
      |Real.log b| ≤ 20*Real.log N → ∀ {k r : ℕ} {X : Z → ℝ}, CellsAt μ N b z C k r X →
      μ.real {ω | (1+|Real.log z|)^r *
        nonlinearIncrementThreshold (Colored.coeff C J) ((1+Real.log N)^k) N z b < |X ω|} ≤
      4*Real.exp (-(J*N*z^2)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_nonlinear_logPalette_le_exp hf
    (by positivity : 0 ≤ C*(22+|Real.log f|)^4)] with N hn hp
  intro z b hz hu hb hl k r X a
  have hpos := (threshold hf hn).trans_le hz
  have ht := Real.log_nonneg hn
  have hcount : (Fintype.card (Fin a.colors):ℝ) ≤ Real.exp (N*z^2) := by
    rw [Fintype.card_fin]
    refine a.count.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (logMass_large b z)) (logMass_upper hf hn hz hu hl) 4) hc.le).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact hp (by decide : 1 ≤ (4:ℕ)) hz
  have h := measure_nonlinearLocalApprox_single_increment_le
    (fun ω => X ω/(1+|Real.log z|)^r) a.cell a.measurable
    a.indep k hc.le hc le_rfl hc.le hc hb hn hpos hj hcount a.pow a.mom a.w
    a.weight a.quadratic a.localized
  simp only [Fintype.card_fin] at h
  refine (measureReal_mono ?_).trans h
  intro ω hω
  have hw : nonlinearIncrementThreshold (Colored.coeff C J) ((1+Real.log N)^k) N z b <
      |X ω / (1+|Real.log z|)^r| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+|Real.log z|)^r),lt_div_iff₀' (by positivity)]
    exact hω
  exact lt_of_le_of_lt (threshold_at (N := N) hc hj hb
    (by positivity : 0 ≤ (1+Real.log N)^k) hpos a.count) hw

end PointCut
end Critical.Shield.Method

