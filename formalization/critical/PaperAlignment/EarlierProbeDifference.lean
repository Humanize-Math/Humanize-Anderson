import PaperAlignment.EarlierProbeEnergy

/-! Comparison of two probe insertions with the same unbounded kinetic part. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeDiffUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}



variable {V V' : Op} {a b : UnitTorusDomain} {v : Input} {t : ℝ}

theorem earlier_probe_difference
    (ha : ‖(a:H)‖ ≤ t*C) (hb : ‖(b:H)‖ ≤ t*C) (ht : 0 < t)
    (hu : ‖(a:H)-(b:H)‖ ≤ t*E)
    (h₁ : ‖kineticJet v.2.1 a‖ ≤ F) (h₂ : ‖kineticJet v.2.1 b‖ ≤ F)
    (h₃ : ‖(V'-V) (a:H)‖ ≤ t*C*((‖V‖+‖V'‖)*E+2*L)) :
    let S := F + (‖V‖+‖V'‖)*(t*C)
    |-Screen.form (insertion v V) a/t - -Screen.form (insertion v V') b/t| ≤
      (2*S*E + C*(t*C*((‖V‖+‖V'‖)*E+2*L))) ∧
      |-Screen.form (insertion v V') b/t| ≤ S*C := by
  intro S
  let T := t*C*((‖V‖+‖V'‖)*E+2*L)
  have hc := (norm_nonneg _).trans ha
  have he := (norm_nonneg _).trans hu
  have ht' := (norm_nonneg _).trans h₃
  have hf := (norm_nonneg _).trans h₁
  have hS : 0 ≤ S := by unfold S; positivity
  have hV : ‖insertion v V a‖ ≤ S := by
    refine (norm_add_le (kineticJet v.2.1 a) (V (a:H))).trans (add_le_add h₁ ?_)
    exact (V.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) ha
      (norm_nonneg _) (by positivity))
  have hV' : ‖insertion v V' b‖ ≤ S := by
    refine (norm_add_le (kineticJet v.2.1 b) (V' (b:H))).trans (add_le_add h₂ ?_)
    exact (V'.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) hb
      (norm_nonneg _) (by positivity))
  constructor
  · have hi : ⟪insertion v V' b,(b:H)⟫_ℂ - ⟪insertion v V a,(a:H)⟫_ℂ =
        ⟪insertion v V a,(b:H)-(a:H)⟫_ℂ +
        (⟪(b:H)-(a:H),kineticJet v.2.1 b⟫_ℂ + ⟪V' ((b:H)-(a:H)),(b:H)⟫_ℂ) +
        ⟪(V'-V) (a:H),(b:H)⟫_ℂ := by
      change ⟪kineticJet v.2.1 b+V' (b:H),(b:H)⟫_ℂ -
        ⟪kineticJet v.2.1 a+V (a:H),(a:H)⟫_ℂ =
        ⟪kineticJet v.2.1 a+V (a:H),(b:H)-(a:H)⟫_ℂ + _ + _
      simp only [inner_sub_left,inner_sub_right,map_sub,inner_add_left,
        ContinuousLinearMap.sub_apply,JetCut.kinetic_symm]
      abel
    rw [←sub_div,neg_sub_neg,abs_div,abs_of_pos ht,div_le_iff₀ ht,Screen.form,Screen.form,
      ←Complex.sub_re,hi]
    have hu' : ‖(b:H)-(a:H)‖ ≤ t*E := by rw [norm_sub_rev]; exact hu
    have h₄ := (norm_inner_le_norm (𝕜:=ℂ) (insertion v V a) ((b:H)-(a:H))).trans
      (mul_le_mul hV hu' (norm_nonneg _) hS)
    have h₅ := (norm_inner_le_norm (𝕜:=ℂ) ((b:H)-(a:H)) (kineticJet v.2.1 b)).trans
      (mul_le_mul hu' h₂ (norm_nonneg _) he)
    have h₆ := (norm_inner_le_norm (𝕜:=ℂ) (V' ((b:H)-(a:H))) (b:H)).trans
      (mul_le_mul ((V'.le_opNorm _).trans (mul_le_mul
        (le_add_of_nonneg_left (norm_nonneg V)) hu' (norm_nonneg _) (by positivity))) hb
        (norm_nonneg _) (by positivity))
    have h₇ := (norm_inner_le_norm (𝕜:=ℂ) ((V'-V) (a:H)) (b:H)).trans
      (mul_le_mul h₃ hb (norm_nonneg _) ht')
    exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add h₄ ((norm_add_le _ _).trans
        (add_le_add h₅ h₆)))) h₇).trans_eq (by unfold S; ring)))
  rw [abs_div,abs_neg,abs_of_pos ht,div_le_iff₀ ht]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    ((mul_le_mul hV' hb (norm_nonneg _) hS).trans_eq (by ring)))

end Room
end Gauge
end Critical.Shield.Method.Vary