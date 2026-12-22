import PaperAlignment.CommonPhiRefChart
import PaperAlignment.CommonPhiStrict

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace Allowed
variable {G₂ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8)) (h₂ : matrixCube G₂ (1/8))
  {L' : ℝ} {x y : State} (h : Allowed s L x) (g : Allowed s L' y) (hj : j < s.grid.k)
  (z : Space Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ
local notation "α₂" => matrixHeat G₂ h₂
include hj in
theorem movingCompare {η ε : ℝ} (he' : 0 ≤ ε) (hh' : ∀ i k, |Gₐ i k-G₂ i k| ≤ ε)
    (hk : ‖x.2.2-y.2.2‖*s.reserve ≤ η)
    (hv : ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip h₂).pre j).V z‖ ≤ η) :
    VaryMatrix.Above α₀ (((h.phiStrip hₐ).pre j).A z) α₂ (((g.phiStrip h₂).pre j).A z)
      τ (17*η*(τ/δ₀)+32*ε/τ*(τ/δ₀)) := by
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he (i l) : |G x i l - G y i l| ≤ ‖x.2.2-y.2.2‖ := by
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact norm_le_pi_norm (x.2.2-y.2.2) (Trajectory.Body.index i l)
  have hb : Above α₂ (((h.phiStrip hₐ).pre j).A z) α₂ (((g.phiStrip h₂).pre j).A z) τ
      (17*η*(τ/δ₀)) := by
    obtain ⟨hG,hs⟩ := h.phiSymbol hₐ j
    obtain ⟨hH,hu⟩ := g.phiSymbol h₂ j
    refine Prescribed.compare_scaled ht hd hG hH hs hu
      (g.phiLower h₂ hj.le z (s.grid.step j hj).1 (s.grid.drift j hj).2)
      (norm_nonneg _) he hv (g.phiBounded h₂ hj.le z) ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) s.startTime_pos.le) (norm_nonneg _)).trans hk
    have hs : δ₀/τ ≤ s.reserve := by
      exact (div_le_div_of_nonneg_right
        (show δ₀ ≤ q.setup.potential+1 by linarith only [q.setup.small,q.setup.bound]) ht.le).trans
        (div_le_div_of_nonneg_left (add_nonneg q.setup.bound zero_le_one)
          s.startTime_pos (s.grid.first _ hj))
    have hh := (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hk
    rw [← mul_div_assoc,div_le_iff₀ ht] at hh
    rwa [← mul_div_assoc,le_div_iff₀ hd]
  
  intro u
  have hg := g.phiLower h₂ hj.le z (s.grid.step j hj).1 (s.grid.drift j hj).2 u
  have hm : ‖(u:UnitTorusL2)‖^2 ≤ τ/δ₀*Screen.level α₂ (Screen.form (((g.phiStrip h₂).pre j).A z)) τ u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ τ/δ₀))
    rw [Screen.mass]
    exact le_of_eq (by field_simp; ring)
  have heq : Screen.level α₀ (Screen.form (((h.phiStrip hₐ).pre j).A z)) τ u =
      Screen.level α₂ (Screen.form (((h.phiStrip hₐ).pre j).A z)) τ u +
      Local.quad (Screen.corr α₀ τ-Screen.corr α₂ τ) u := by
    simp only [Screen.level,Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    ring
  rw [heq,←add_assoc,add_mul]
  refine add_le_add (hb u) (((le_abs_self _).trans (Local.quad_bound _ _)).trans ?_)
  exact (mul_le_mul (Freeze.corr_sharp hₐ h₂ ht he' hh') hm (sq_nonneg _)
    (by positivity)).trans_eq (by ring)
end Allowed

namespace PhiPlane
def Approaching (H : ℕ → KineticMatrix) (Gₐ : KineticMatrix) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 ≤ e n ∧ ∀ i k, |H n i k-Gₐ i k| ≤ e n

end PhiPlane
end Critical.Shield.Prescribed
