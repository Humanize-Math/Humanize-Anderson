import Critical.OriginMaskActual
import Critical.OriginMassVanishing

/-! Average only over activated sites with their true probability.
The high deterministic flow Lipschitz bound is confined to the short
geometric initial prefix of the mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
variable {σ κ : ℝ}

theorem bill_int (σ : ℝ) (l : ℕ) : Integrable (h.bill σ l) ν₀ := by
  apply integrable_finset_sum
  intro i _
  exact (integrable_const _).indicator (m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 l i)

theorem bill_nn (σ : ℝ) (l : ℕ) (z : ℕ → Ω) : 0 ≤ h.bill σ l z := by
  have hc := maskPrice_nonneg m
  have ha := amplification_nonneg m
  exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => by positivity) z

theorem bill_le (hj : j ≤ s.grid.k) (ha : h.Activation j R) (hr : 0 ≤ R)
    (σ : ℝ) {l : ℕ} (hl : l < j) :
    (∫ z, h.bill σ l z ∂ν₀) ≤
      maskPrice m * (σ^2/s.startTime)^2 * R * (1+amplification m)^l := by
  let V := maskPrice m*(1+amplification m)^l*σ^4
  have hc := maskPrice_nonneg m
  have hh := amplification_nonneg m
  have hv : 0 ≤ V := by unfold V; positivity
  have hm i : MeasurableSet (h.alarmCell l i) := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 l i
  have he (i) : (∫ z, (h.alarmCell l i).indicator (fun _ => V) z ∂ν₀) ≤ R*V := by
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul,alarmCell,m.readMask_real]
    exact mul_le_mul_of_nonneg_right (ha l hl i) hv
  have ht := hl.trans_le hj
  have h₀ := s.startTime_pos
  have hn := s.grid.pos (l+1)
  have hi := s.grid.first (l+1) ht
  have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
  have hb := Seed.count_small hn ((s.grid.tiles l).number (Real.sqrt_pos.mpr hn) hu)
  have hd : ((s.grid.tiles l).n:ℝ) ≤ 1/s.startTime^2 :=
    (le_div_iff₀ (sq_pos_of_pos h₀)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hi 2) (Nat.cast_nonneg _)).trans hb)
  unfold bill
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (hm i))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd (mul_nonneg hr hv)).trans_eq (by unfold V; ring)

def totalBill (σ : ℝ) (j : ℕ) (z : ℕ → Ω) :=
  ∑ l ∈ Finset.range j, h.bill σ l z

theorem totalBill_int (σ : ℝ) (j : ℕ) : Integrable (h.totalBill σ j) ν₀ :=
  integrable_finset_sum _ fun i _ => h.bill_int σ i

theorem totalBill_nn (σ : ℝ) (j : ℕ) (z : ℕ → Ω) : 0 ≤ h.totalBill σ j z :=
  Finset.sum_nonneg fun i _ => h.bill_nn σ i z

theorem totalBill_bound (hj : j ≤ s.grid.k) (ha : h.Activation j R) (hr : 0 ≤ R)
    (σ : ℝ) :
    (∫ z, h.totalBill σ j z ∂ν₀) ≤
      maskPrice m * (σ^2/s.startTime)^2 * R * (2+amplification m)^j := by
  have hc := maskPrice_nonneg m
  have hn := amplification_nonneg m
  have hh (n : ℕ) :
      ∑ l ∈ Finset.range n, (1+amplification m)^l ≤ (2+amplification m)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+amplification m)
        (by linarith : 1+amplification m ≤ 2+amplification m) n
      linarith only [ih,h',mul_nonneg (pow_nonneg (show 0 ≤ 2+amplification m by positivity) n) hn]
  unfold totalBill
  rw [integral_finset_sum _ (fun i _ => h.bill_int σ i)]
  refine (Finset.sum_le_sum (fun l hl => h.bill_le hj ha hr σ (Finset.mem_range.mp hl))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hh j) (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
