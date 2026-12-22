import Critical.TransitArcMeanSignal
import Critical.AlarmCorrectionTests
import Critical.FastDropPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanShiftSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcMeanShiftOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

variable {e : Modes.Sample Ω} {α : ℕ → ℝ} {Y₀ : ℝ → Modes.Sample Ω}



variable {δ : ℝ}

theorem Secure.fold_screen (h : Secure d s a M) (g : Secure d t x B) (Q : Ω → Op) (z : Ω) :
    moved d t a Q x z =
      transport (reaction d t x z) (screen t x - screen s a) (changeScreen d t s a Q z) := by
  have he := transport_trans (U:=screen s a-screen t a) (V:=screen t x-screen t a)
    (R:=reaction d s a z) (S:=reaction d t x z)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (h.solve z).1 (g.solve z).1)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (g.solve z).1 (h.solve z).1) (Q z)
  rw [sub_sub_sub_cancel_right] at he
  exact he

private theorem mean_cap (h : Secure d s a M) (hs : 1/s ≤ H) : ‖screen s a‖ ≤ H := by
  rw [screen_eq h.positive h.small]
  exact (TestingScale.corr_size _ h.positive).trans (by rwa [← one_div])

private theorem mean_sides (h : 256 ≤ H) : 1+H*(H+H) ≤ H^3 := by
  have hh : 1 ≤ H := by linarith only [h]
  linarith only [one_le_pow₀ (n:=2) hh,mul_le_mul_of_nonneg_right h (sq_nonneg H)]

theorem Secure.fold_norm (h : Secure d s a M) (g : Secure d t x B)
    (hH : 256 ≤ H) (hs : 1/s ≤ H) (ht : 1/t ≤ H) (hb : B ≤ H)
    (z : Ω) (hQ : ‖changeScreen d t s a Q z‖ ≤ σ*H^8) :
    ‖moved d t a Q x z‖ ≤ σ*H^14 := by
  let R := reaction d t x z
  let T := screen t x - screen s a
  have hh : 0 < H := by linarith only [hH]
  have hσ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hQ) (pow_pos hh 8)
  have hr : ‖R‖ ≤ H := (g.solve z).2.trans hb
  have hv : ‖T‖ ≤ H+H :=
    (norm_sub_le _ _).trans (add_le_add (mean_cap g ht) (mean_cap h hs))
  have hl : ‖1-R*T‖ ≤ H^3 := by
    refine (norm_sub_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul hr hv (norm_nonneg _) hh.le))).trans (mean_sides hH))
  have hu : ‖1-T*R‖ ≤ H^3 := by
    refine (norm_sub_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul hv hr (norm_nonneg _) (by positivity)))).trans ?_)
    rw [mul_comm (H+H)]
    exact mean_sides hH
  rw [h.fold_screen g,transport]
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hl hQ (norm_nonneg _) (by positivity))) hu
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Critical.LinearFlow.Meter
