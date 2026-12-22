import Critical.OriginMassMeter

/-! Scale factors in the pure mass measurement. The insertion tail
is summed before using any polynomial estimates on the inverse. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassRatesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Charge
variable {t : ℝ}

theorem mass_spread (hu : A ≤ -w.1) :
    (q.setup.potential/s.startTime)*h.data.i.ε^2 ≤
      q.setup.potential*(8*((2+1)+B+1)*Real.exp 2) := by
  let i := (record s.pos 0).i
  let K := 8*((2+1)+B+1)*Real.exp 2
  have hb := (s.start 0).hb
  have hk : 0 ≤ K := by unfold K; positivity
  have hi : 1/i.ε^2 ≤ 1/h.data.i.ε^2 := by
    rw [inv_sq,inv_sq,data]
    unfold i
    rw [record_length,record_length]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hl := (micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i).trans
    (mul_le_mul_of_nonneg_right hi hk)
  rw [← mul_one_div q.setup.potential]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl q.setup.bound)
    (sq_nonneg h.data.i.ε)).trans_eq ?_
  have hp := h.data.i.positive
  change _ = q.setup.potential*K
  unfold K
  field_simp

theorem layer_charge (s : Gauge W φ m B A) (ht : 0 < t) (b : ℝ) :
    layerCharge s t (Real.exp (-b*A)) =
      144000000*(q.setup.potential/s.startTime)*Real.exp (-(b/4)*A) := by
  have hv := q.setup.bound
  have hh := s.startTime_pos
  have he : Real.sqrt (Real.exp (-b*A)) = (Real.exp (-(b/4)*A))^2 := by
    rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [layerCharge,he,show (81:ℝ) = 9^2 by norm_num,← mul_pow,← mul_pow,Real.sqrt_sq
    (by positivity)]
  field_simp
  ring

theorem layer_control (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), N ≤ A → A ≤ -w.1 → ∀ {t : ℝ}, 0 < t →
    ∀ j ≤ s.grid.k, (j:ℝ)*layerCharge s t (Real.exp (-b*A))*h.data.i.ε^2*Real.sqrt N ≤ 1 := by
  let C := q.setup.potential*(8*((2+1)+B+1)*Real.exp 2)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) (b/4)
    (by positivity)).const_mul (|q.setup.loss.K| *144000000*C)
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ)] with N hu hn
  intro A m s w h hN hw t ht j hj
  have hh := hU A (hu.trans hN)
  rw [Real.rpow_natCast] at hh
  have hj' : (j:ℝ) ≤ |q.setup.loss.K| *A := (Nat.cast_le.mpr hj).trans
    (s.grid.count.trans (mul_le_mul_of_nonneg_right (le_abs_self _) s.pos.le))
  have hn' : Real.sqrt N ≤ A := (Real.sqrt_le_iff.mpr
    ⟨s.pos.le,hN.trans (le_self_pow₀ (hn.trans hN) (by decide))⟩)
  have hc : 0 ≤ C := by have := q.setup.bound; have := (s.start 0).hb; unfold C; positivity
  have hp := s.pos
  have hv := q.setup.bound
  have hs := s.startTime_pos
  rw [layer_charge s ht]
  calc
    _ = j*144000000*((q.setup.potential/s.startTime)*h.data.i.ε^2)*
        Real.exp (-(b/4)*A)*Real.sqrt N := by ring
    _ ≤ (|q.setup.loss.K| *A)*144000000*C*Real.exp (-(b/4)*A)*A := by
      have hh' : (q.setup.potential/s.startTime)*h.data.i.ε^2 ≤ C := h.mass_spread hw
      gcongr
    _ = |q.setup.loss.K| *144000000*C*(A^2*Real.exp (-(b/4)*A)) := by ring
    _ ≤ 1 := hh

theorem noise_control (hp : w ∈ Plate β J A) (hn : 1 ≤ N) (hg : 0 < h.data.g)
    (hq : h.data.g^2*N ≤ 64) :
    h.startCost*h.data.i.ε^2*Real.sqrt N ≤ 8*Real.sqrt (Outer.energyPrice φ) + 128*|J| := by
  have hh := h.data.i.positive
  have he : Real.sqrt (h.data.g^2*(Outer.energyPrice φ/h.data.i.ε^4)) * h.data.i.ε^2 =
      h.data.g * Real.sqrt (Outer.energyPrice φ) := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hg.le,
      Real.sqrt_div (by unfold Outer.energyPrice; positivity),
      show h.data.i.ε^4 = (h.data.i.ε^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    field_simp
  have hm : |h.data.c-1| ≤ 2*|J| *h.data.g^2/h.data.i.ε^2 := by
    rw [data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans hn,le_self_pow₀ hn (by decide)⟩
  have hq' : h.data.g*Real.sqrt N ≤ 8 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 8),mul_pow,
      Real.sq_sqrt (zero_le_one.trans hn)]
    norm_num
    exact hq
  rw [startCost,add_mul,he,add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hq' (Real.sqrt_nonneg _)
  have hd := (le_div_iff₀ (sq_pos_of_pos hh)).mp hm
  refine (mul_le_mul hd hs (Real.sqrt_nonneg _) (by positivity)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hq (abs_nonneg J)]

end Room
end Gauge
end Critical.Shield.Method.Vary
