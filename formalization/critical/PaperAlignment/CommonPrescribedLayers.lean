import PaperAlignment.CommonPrescribedPosition
import Critical.MeterPath

/-! The actual decision form uses the fixed reference at every level. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

structure Plane (s : Gauge W φ m B A) {Gₐ : KineticMatrix}
    (hₐ : matrixCube Gₐ (1/8)) (w : Input) : Prop extends Position s w where

namespace Plane
variable (h : Plane s hₐ w)

def stage (j : ℕ) := (h.allowed.strip hₐ).pre j
def phase (j : ℕ) (z : Space Ω) := (h.stage j).V z
def layer (j : ℕ) (z : Space Ω) := (h.stage j).A z

theorem decision_gap (hj : j < s.grid.k) (z : Space Ω) :
    Screen.Lower (decisionMatrix) (Screen.form (h.layer j z)) (s.grid.t (j+1)) (10*q.setup.δ) :=
  h.allowed.lower hₐ hj.le z (s.grid.step j hj).1 (s.grid.drift j hj).2

def stability (s : Gauge W φ m B A) (j : ℕ) :=
  17 * (s.reserve+1) * (s.grid.t (j+1)/(10*q.setup.δ))

theorem stability_pos (s : Gauge W φ m B A) (j : ℕ) : 0 < stability s j := by
  have hd := q.setup.pos
  have ht := s.grid.pos (j+1)
  have hn := s.reserve_pos
  unfold stability
  positivity

variable (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem layer_comparison (h : Plane s hₐ w) (g : Plane s hₐ u) {ε : ℝ} (hd : dist w u ≤ ε)
    (hv : ‖h.phase j z - g.phase j z‖ ≤ ε) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (ε * stability s j) := by
  have hp := s.reserve_pos
  have he := dist_nonneg.trans hd
  have hk : ‖w.2.1.2.2-u.2.1.2.2‖*s.reserve ≤ ε*(s.reserve+1) :=
    mul_le_mul (Position.kinetic_dist.trans hd) (le_add_of_nonneg_right zero_le_one) hp.le he
  have hv' := hv.trans (le_mul_of_one_le_right he (le_add_of_nonneg_left hp.le))
  rw [show ε*stability s j = 17 * (ε*(s.reserve+1)) * (τ/(10*q.setup.δ)) by
    unfold stability; ring]
  exact Allowed.gate_compare hₐ h.allowed g.allowed hj z hk hv'

include hj in
theorem layer_approximates (ha : ∀ n, Plane s hₐ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z))) :
    Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
      (fun n => (ha n).layer j z) τ := by
  intro ε he
  let C := (stability s j)
  have hc : 0 < C := stability_pos s _
  have hp : 0 < ε/C := div_pos he hc
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hp)] with n hn hm
  have h₁ := layer_comparison hj z (ha n) h hn.le hm.le
  rw [dist_comm] at hn
  rw [norm_sub_rev] at hm
  have h₂ := layer_comparison hj z h (ha n) hn.le hm.le
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  exact ⟨h₂,h₁⟩

include hj in
theorem layer_rates (ha : ∀ n, Plane s hₐ (a n)) (hb : ∀ n, Plane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (decisionMatrix)
      ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.layer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*(stability s j)
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (stability_pos s _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := layer_approximates h hj z ha ch.fst cp.fst 1 zero_lt_one
  have hy := layer_approximates h hj z hb ch.snd cp.snd 1 zero_lt_one
  filter_upwards [hx,hy,ch.ne,ch.bound,cp.bound] with n hn hm ht ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(ha n).phase j z - (hb n).phase j z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  have h₁ := layer_comparison hj z (ha n) (hb n) hp hq
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  have h₂ := layer_comparison hj z (hb n) (ha n) hp hq
  intro f
  rw [Local.rate,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  have he : 0 ≤ |θ n| * L * (stability s j) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hl.le) (stability_pos s _).le
  unfold Local.energy C
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁ f,mul_le_mul_of_nonneg_left (hm.2 f) he],
    by linarith only [h₂ f,mul_le_mul_of_nonneg_left (hn.2 f) he]⟩

#print axioms layer_rates
end Plane
end Critical.Shield.Prescribed
