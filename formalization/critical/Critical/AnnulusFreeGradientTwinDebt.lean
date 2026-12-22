import Critical.AnnulusFreeGradientTwinPlay
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeDriftDebtFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar
variable {u v : Method.Tape j}


def PairedAmounts (j : ℕ) (M γ : ℝ) :=
  LocalAmounts m h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j M γ

variable {h}

theorem PairedAmounts.play (ha : h.PairedAmounts j M γ) (hj : j < s.grid.k)
    (hM : 0 < M) (hx : matchOn j u v x R) (hr : 4*Real.sqrt (τ) ≤ R)
    (hf : Screen.Supported f (testing (R/4) x)) :
    (τ)*‖(h.play j j).V u (f:H)-(h.play j j).V v (f:H)‖ ≤
      Cascade.debt s.grid M γ (R/2) j * ‖(f:H)‖ := by
  have hw := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hp : 0 < R := by linarith only [hr,hw]
  have hb := hx.shrink (y:=x) (ρ:=R/4) (by rw [dist_self];linarith only [hp])
  refine h.play_drift hb hf (fun k => M*Cascade.weight γ (R/2/Real.sqrt (s.grid.t (k+1))))
    (fun _ _ => (mul_pos hM (Cascade.weight_pos _ _)).le) ?_ le_rfl
  intro k hk z hz
  have he := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hk.le) hj)
  have hu := ha k hk.le (by positivity : 0 ≤ R/2) (hx.shrink (y:=z) (by linarith only [hz,hr,he]))
  change _ ≤ M*Real.exp (-γ*(R/2/Real.sqrt (s.grid.t (k+1))))
  rw [neg_mul]
  exact hu

theorem PairedAmounts.potential (ha : h.PairedAmounts j M γ) (hj : j < s.grid.k)
    (hM : 0 < M) {z z' : ℕ → Ω}
    (hx : matchOn j (m.restoredTape W φ h.data.i s.grid j z)
      (m.restoredTape W φ h.data.i s.grid j z') x R)
    (hr : 4*Real.sqrt (τ) ≤ R) (hf : Screen.Supported f (testing (R/4) x)) :
    (τ)*‖s.potentialAt j w z (f:H)-s.potentialAt j w z' (f:H)‖ ≤
      Cascade.debt s.grid M γ (R/2) j * ‖(f:H)‖ := by
  rw [← h.play_current,← h.play_current]
  exact ha.play hj hM hx hr hf

end Room
end Gauge
end Critical.Shield.Method.Vary
