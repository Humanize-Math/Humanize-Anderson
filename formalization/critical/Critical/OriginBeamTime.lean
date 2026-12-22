import Critical.OriginBeamNoise

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamTimeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamTimeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



theorem power_budget {ℓ : ℝ} (p : Fit N A θ) (ht : 100000 ≤ root N)
    (hs : Small (root N) g ℓ) (h₁ : 1 ≤ A*g^2) (h₂ : g^2*N ≤ 64) :
    root N*(beamRate A*(g*ℓ^2)^2)/16 ≤ g/10000 ∧
      3*root N^(-200:ℤ) ≤ g/10000 := by
  let t := root N
  have hn := zero_lt_one.trans p.positive
  have ha := hn.trans_le p.low
  have hu := zero_lt_one.trans_le hs.unit
  have hg := hs.positive
  have h₃ : (g*t^50)^2 = g^2*N := by
    unfold t
    rw [mul_pow,← pow_mul,show 50*2 = 100 by decide,hundred hn]
  have h₄ : 1/2 ≤ g*t^50 := by
    apply (sq_le_sq₀ (by norm_num) (by unfold t; positivity)).mp
    rw [h₃]
    linarith only [h₁,mul_le_mul_of_nonneg_right p.high (sq_nonneg g)]
  have h₅ : g*t^50 ≤ 8 := by
    apply (sq_le_sq₀ (by unfold t; positivity) (by norm_num)).mp
    rw [h₃];linarith only [h₂]
  have h₆ : beamRate A ≤ t^26 := by
    rw [← Real.rpow_le_rpow_iff (by unfold beamRate; positivity : 0 ≤ beamRate A)
      (by unfold t; positivity : 0 ≤ t^26) (by norm_num : (0:ℝ) < 4)]
    unfold t
    rw [beamRate,← Real.rpow_mul ha.le,show (1/4:ℝ)*4=1 by norm_num,Real.rpow_one,
      show (4:ℝ)=↑(4:ℕ) by norm_num,Real.rpow_natCast,← pow_mul,
      show 26*4=100+4 by decide,pow_add,hundred hn]
    exact p.high.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (le_trans (by linarith only [ht] : 2 ≤ root N) (le_self_pow₀ hs.unit (by decide))) hn.le))
  have hl := pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 2
  have h₇ := mul_le_mul_of_nonneg_left
    (mul_le_mul h₆ (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl hg.le) 2)
      (sq_nonneg _) (by unfold t; positivity)) hu.le
  have h₈ : t^35*100000 ≤ t^50 :=
    (mul_le_mul_of_nonneg_left ht (by unfold t;positivity : 0 ≤ t^35)).trans
      ((by unfold t;ring : t^35*root N=t^36).trans_le (pow_le_pow_right₀ hs.unit (by decide)))
  have h₉ : 100000 ≤ t^150 := ht.trans (le_self_pow₀ hs.unit (by decide))
  constructor
  · unfold t at *
    linarith only [h₇,mul_le_mul_of_nonneg_left h₈ (sq_nonneg g),
      mul_le_mul_of_nonneg_left h₅ hg.le,hg]
  · change 3*t^(-(↑(200:ℕ)):ℤ) ≤ _
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,div_le_iff₀ (by unfold t; positivity)]
    have hh := mul_le_mul h₄ h₉ (by norm_num)
      (by unfold t; positivity : 0 ≤ g*t^50)
    rw [mul_assoc,← pow_add] at hh
    linarith only [hh]

theorem outside_budget {ε X : ℝ} (ha : 1 ≤ A) (he : Real.exp (-(2*A)) ≤ ε)
    (hx : |X| ≤ A) (hu : B ≤ A) :
    let H₀ := (1/ε^2)*(X*A)^2
    let H₁ := (B/ε^2)*((X*A)^2+1)
    H₀ ≤ Real.exp (10*A) ∧ H₁ ≤ Real.exp (10*A) := by
  have hp := zero_lt_one.trans_le ha
  have hε := (Real.exp_pos _).trans_le he
  have hh : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hv : (X*A)^2 ≤ Real.exp (4*A) := by
    have hc := mul_le_mul (hx.trans hh) hh hp.le (Real.exp_pos _).le
    rw [show (4:ℝ)*A=2*(A+A) by ring,two_mul,Real.exp_add,Real.exp_add,← sq]
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) hc 2
  have hn : 1/ε^2 ≤ Real.exp (4*A) := by
    refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (Real.exp_pos _).le he 2)).trans_eq ?_
    rw [one_div,sq,← Real.exp_add,← Real.exp_neg]
    congr 1;ring
  intro H₀ H₁
  refine ⟨(mul_le_mul hn hv (sq_nonneg _) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add];gcongr;linarith only [ha]),?_⟩
  have hz : (X*A)^2+1 ≤ Real.exp A * Real.exp (4*A) := by
    have hd := Real.add_one_le_exp (4*A)
    nlinarith only [hv,hd,ha,Real.add_one_le_exp A]
  have hb : B/ε^2 ≤ Real.exp A*Real.exp (4*A) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (hu.trans hh) (by simpa only [one_div] using hn) (by positivity) (Real.exp_pos _).le
  exact (mul_le_mul hb hz (by positivity) (by positivity)).trans_eq (by
    simp only [← Real.exp_add];congr 1;ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary

