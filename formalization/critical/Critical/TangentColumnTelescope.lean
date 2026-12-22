import Critical.TangentColumnDrop

/-! The sum of all intervening insertions acting on a fixed earlier
column is negligible, without conditioning the terminal sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseColumnTelescopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Outer.Block
local notation "e₀" => torusOperatorMode 1
variable {σ t τ : ℝ}


private theorem sparse_scale (K C : ℝ) :
    ∀ᶠ A in atTop, K*A * (C*Real.sqrt (9^4*Real.exp (-(1/50)*A))) ≤ A⁻¹ := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) (1/100)
    (by norm_num)).const_mul (K*C*81)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with A hA ha
  have he : Real.sqrt (9^4*Real.exp (-(1/50)*A)) = 81*Real.exp (-(1/100)*A) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,show -(1/(100:ℝ))*A + -(1/100)*A =
      -(1/50)*A by ring]
    norm_num
  rw [he,← one_div,le_div_iff₀ ha]
  simp only [Real.rpow_natCast] at hA
  linarith only [hA]

theorem column_layers (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {w : Input} {s : Gauge W φ m B A} (h : s.Room w)
      {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.grid.k), h.Activation j (Real.exp (-(1/50)*A)) →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc i), 2*Real.pi*Real.exp y ≤ 1 →
      ∀ k : I, Capped ν₀ 2
        (fun z => (h.fixedField j z - h.fixedField i z)
          ((h.contact (hij.trans hj) hy).G z (e₀ k))) A⁻¹ := by
  obtain ⟨C,hC,hc⟩ := column_drop W φ m B
  filter_upwards [sparse_scale q.setup.loss.K C] with A hA
  intro w s h i j hij hj ha y hy hπ k
  let a := h.contact (hij.trans hj) hy
  let X (z : ℕ → Ω) := a.G z (e₀ k)
  let r := Real.exp (-(1/50)*A)
  let b := C*Real.sqrt (9^4*r)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hb : 0 ≤ b := by unfold b; positivity
  have he : a.S = (Real.exp y)^2 := by
    change (Real.exp (- -y))^2 = _
    rw [neg_neg]
  have hstep (l : ℕ) (hi : i ≤ l) (hl : l < j) : Capped ν₀ 2
      (fun z => (h.fixedField (l+1) z - h.fixedField l z) (X z)) b := by
    have hh := hl.trans_le hj
    have hs : (Real.exp y)^2 ≤ s.grid.t (l+1) := by
      have hh' : i+1 ≤ s.grid.k := (Nat.succ_le_succ hi).trans hh
      have ht : (Real.exp y)^2 ≤ (Real.exp (s.grid.logPoint (i+1)))^2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hy.2) _
      rw [Mesh.logPoint,min_eq_left hh',Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
        Real.sq_sqrt (s.grid.pos _).le] at ht
      exact ht.trans (s.grid.increasing (Nat.succ_le_succ hi) hh)
    exact hc h (hij.trans hj) hy (Real.exp_pos _) hπ he hh hs hr
      (fun n hn => ha n (hn.trans_le hl)) k
  have hv (l : ℕ) (hi : i ≤ l) (hl : l ≤ j) :
      Capped ν₀ 2 (fun z => (h.fixedField l z - h.fixedField i z) (X z)) (l*b) := by
    induction l,hi using Nat.le_induction with
    | base =>
      simp only [sub_self,ContinuousLinearMap.zero_apply]
      exact (Bound.zero.capped).mono (by positivity)
    | succ l hi ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine (ih (Nat.le_of_succ_le hl)).split (hstep l hi hl) (by decide)
        (.of_forall fun z => ?_)
      simp only [ContinuousLinearMap.sub_apply]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      abel
  exact (hv j hij le_rfl).mono ((mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hj).trans s.grid.count) hb).trans hA)

end Room
end Gauge
end Critical.Shield.Method.Vary
