import PaperAlignment.EarlierFocusedCenter
import PaperAlignment.EarlierFocusedUnit

/-! Old probe contributions charged to two fixed RMS weights per endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedFundsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2900000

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
open RealAxis.HeatSymbol
open Board Tangent Tangent.Even Tangent.Even.Pieces Shot.Thermal
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "U₀" => UnitTorusL2
variable {i : ℕ} {u : ℝ} {x : UnitTorus} {z z' : ℕ → Ω}
variable {L κ γ R α : ℝ} {f : U₀}


variable {h} {hj : j < s.grid.k} {hi : i ≤ s.grid.k} {hu : u ∈ s.grid.arc i}
  {a b : UnitTorus} {σ r S Z δ E m₀ : ℝ} {T T' : Op}

theorem EarlierFocusedPrice.single
    (p : h.EarlierFocusedPrice hj hi hu a f z z' L κ γ δ)
    (ht : (τ) ≤ r^2) (hr : Real.sqrt (τ) ≤ S)
    (hk : 0 < κ) (hσ : 0 < σ) (ha : dist a x ≤ S)
    (hZ : let q := h.contact hi hu
      focusUnit (r^2) q.S A L κ γ σ
        (Real.exp (2*κ)*focusRms q.positive T σ x S κ) (q.S*‖T‖) ≤ Z) :
    ‖h.earlierFocusedOld hj hi hu z f T‖ ≤ σ*((τ)*Z) := by
  let q := h.contact hi hu
  have ht₀ := s.grid.pos (j+1)
  have he := earlier_focus_center hk (Real.sqrt_pos.mpr ht₀) hr
    (ha.trans_eq (one_mul S).symm) q.positive T σ
  rw [mul_one] at he
  have hn : 0 ≤ focusRms q.positive T σ a (Real.sqrt (τ)) κ := Real.sqrt_nonneg _
  exact ((p hσ).1 T).trans (focusUnit_bound ht₀ ht q.positive hσ
    (hn.trans he) (mul_nonneg q.positive.le (norm_nonneg _)) he le_rfl hZ)

theorem EarlierFocusedPrice.twin
    (p : h.EarlierFocusedPrice hj hi hu a f z z' L κ γ δ)
    (ht : (τ) ≤ r^2) (hr : Real.sqrt (τ) ≤ r) (hs : r ≤ S)
    (hk : 0 < κ) (hσ : 0 < σ) (ha : dist a x ≤ S) (hb : dist a b ≤ m₀*r)
    (hE : 0 < E) (hd : δ ≤ E) (hE' : E ≤ 1)
    (hZ : let q := h.contact hi hu
      let W := Real.exp (2*κ)*(focusRms q.positive T σ x S κ + focusRms q.positive T' σ x S κ)
      let D := Real.exp (2*κ*m₀)*focusRms q.positive (T-T') σ b r κ/E
      3*focusUnit (r^2) q.S A L κ γ σ (W+D) (q.S*(‖T‖+‖T'‖)/E) ≤ Z) :
    ‖h.earlierFocusedOld hj hi hu z f T - h.earlierFocusedOld hj hi hu z' f T'‖ ≤ σ*((τ)*(Z*E)) ∧
    ‖h.earlierFocusedOld hj hi hu z' f T'‖ ≤ σ*((τ)*Z) := by
  let q := h.contact hi hu
  let V := fun U => focusRms q.positive U σ a (Real.sqrt (τ)) κ
  let W := Real.exp (2*κ)*(focusRms q.positive T σ x S κ + focusRms q.positive T' σ x S κ)
  let D := Real.exp (2*κ*m₀)*focusRms q.positive (T-T') σ b r κ/E
  let B₀ := q.S*(‖T‖+‖T'‖)/E
  have ht₀ := s.grid.pos (j+1)
  have h₀ (U : Op) : 0 ≤ V U := Real.sqrt_nonneg _
  have he (U : Op) : V U ≤ Real.exp (2*κ)*focusRms q.positive U σ x S κ := by
    simpa only [mul_one] using earlier_focus_center hk (Real.sqrt_pos.mpr ht₀)
      (hr.trans hs) (ha.trans_eq (one_mul S).symm) q.positive U σ
  have he₁ : V T+V T' ≤ W := (add_le_add (he _) (he _)).trans_eq (mul_add _ _ _).symm
  have hW := (add_nonneg (h₀ T) (h₀ T')).trans he₁
  have hD₁ : V (T-T') ≤ D*E := by
    unfold D
    rw [div_mul_cancel₀ _ hE.ne']
    exact earlier_focus_center hk (Real.sqrt_pos.mpr ht₀) hr hb q.positive (T-T') σ
  have hD := nonneg_of_mul_nonneg_left ((h₀ _).trans hD₁) hE
  have hB : 0 ≤ B₀ := div_nonneg (mul_nonneg q.positive.le (by positivity)) hE.le
  have hB₀ : q.S*(‖T‖+‖T'‖) = B₀*E := (div_mul_cancel₀ _ hE.ne').symm
  have hp := focusUnit_nn (A:=A) (κ:=κ) (L:=L) (γ:=γ)
    (ht₀.trans_le ht) q.positive hσ (add_nonneg hW hD) hB
  have hq := (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3)).trans hZ
  constructor
  · refine ((p hσ).2.2 T T').trans (focusUnit_pair ht₀ ht q.positive hσ
      (add_nonneg hW hD) hB ?_ ?_ ?_ ?_ hE.le hZ)
    · exact (mul_le_mul_of_nonneg_left hd (h₀ T)).trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (h₀ T')).trans
          (he₁.trans (le_add_of_nonneg_right hD))) hE.le)
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg T')) q.positive.le).trans_eq hB₀
    · exact hD₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW) hE.le)
    · exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) q.positive.le).trans_eq hB₀
  refine ((p hσ).2.1 T').trans (focusUnit_bound ht₀ ht q.positive hσ
    (add_nonneg hW hD) hB ?_ ?_ hq)
  · exact (le_add_of_nonneg_left (h₀ T)).trans (he₁.trans (le_add_of_nonneg_right hD))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg T)) q.positive.le).trans
    (hB₀.trans_le (mul_le_of_le_one_right hB hE'))

end Room
end Gauge
end Critical.Shield.Method.Vary