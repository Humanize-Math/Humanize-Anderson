import Critical.TangentThermalOptic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalOnsetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalOnsetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "r₁" => Tangent.Radii.radius N A θ 1
theorem expansion :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/5000000000 →
      2 * Real.exp 1 * (N^θ)^2 ≤ root N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)).eventually
      (eventually_ge_atTop (2*Real.exp 1))] with N hn hk θ ht
  have hp := zero_lt_one.trans_le hn
  rw [← Real.rpow_mul_natCast hp.le]
  refine (mul_le_mul hk (Real.rpow_le_rpow_of_exponent_le hn
    (show θ*↑(2:ℕ) ≤ 1/200 by push_cast; linarith)) (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add hp,root]
  norm_num

structure Onset (N A θ y : ℝ) : Prop where
  fit : Fit N A θ
  left : Tangent.Radii.radius N A θ 0 ≤ Real.exp y
  right : Real.exp y ≤ (N^θ)^2 * Tangent.Radii.radius N A θ 0
  spread : 2*Real.exp 1*(N^θ)^2 ≤ root N

variable (f : Onset N A θ y)
include f

theorem Onset.ratio (s : Gauge W φ m B A) :
    Real.exp y ^ 2 / s.startTime ≤ startFactor B*A := by
  let i := (record s.pos 0).i
  have hn := zero_lt_one.trans f.fit.positive
  have hx : 1 ≤ root N := Real.one_le_rpow f.fit.positive.le (by norm_num)
  have he : Real.exp y ≤ i.ε * root N ^ 2 := by
    have hu : (N^θ)^2 ≤ root N :=
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.add_one_le_exp 1] :
        1 ≤ 2 * Real.exp 1)).trans f.spread
    have h₀ : (r₀) ≤ i.ε * root N := by
      unfold i
      rw [record_scale]
      exact f.fit.first.2
    exact f.right.trans ((mul_le_mul hu h₀ (f.fit.pos (Nat.zero_le _)).le (zero_le_one.trans hx)).trans_eq (by ring))
  have hs : Real.exp y ^ 2 ≤ i.ε^2*A := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx (by decide : 2*2 ≤ 100)).trans
      ((hundred hn).le.trans f.fit.low)) (sq_nonneg _)
  have hi := i.positive
  have hb := (s.start 0).hb
  have ht : 1/s.startTime ≤ startFactor B * (1/i.ε^2) :=
    (Charge.micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i).trans_eq (mul_comm _ _)
  rw [← mul_one_div]
  exact (mul_le_mul hs ht (one_div_nonneg.mpr s.startTime_pos.le)
    (mul_nonneg (sq_nonneg _) s.pos.le)).trans_eq (by field_simp; ring)

theorem Onset.cover (s : Gauge W φ m B A)
    (hA : 4 ≤ A) (hf : startFactor B ≤ A) :
    A^2*(Real.exp y/2)/4 + 2*Real.exp y < A^4 * Real.sqrt s.startTime := by
  let σ := Real.exp y
  have ha := s.pos
  have hs := s.startTime_pos
  have hh : σ ≤ A*Real.sqrt s.startTime := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hs.le,← div_le_iff₀ hs,sq A]
    exact (f.ratio s).trans (mul_le_mul_of_nonneg_right hf ha.le)
  calc
    _ ≤ A^2*(A*Real.sqrt s.startTime)/4 + 2*(A*Real.sqrt s.startTime) := by
      have he := (half_le_self (Real.exp_pos y).le).trans hh
      gcongr
    _ = (A^3/4+2*A)*Real.sqrt s.startTime := by ring
    _ < _ := by
      have hm : 2*A ≤ A^3 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hA]) ha.le
      exact mul_lt_mul_of_pos_right (by
        linarith only [hm,mul_le_mul_of_nonneg_right hA (pow_nonneg ha.le 3),pow_pos ha 3])
        (Real.sqrt_pos.mpr hs)

omit f in
theorem speed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A), ∀ {y : ℝ}, Onset N A θ y →
    ∀ j < s.grid.k, s.grid.t j ≤ Real.exp y ^ 2 →
    (1+amplification m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro A θ s y p j hj ht
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Real.exp y ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (p.ratio s)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.fit.low))


end Optic
end Gauge
end Critical.Shield.Method.Vary

