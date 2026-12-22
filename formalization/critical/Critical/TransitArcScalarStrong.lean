import Critical.TransitArcScalarPilot
import Critical.OriginSlopeColumn
import Critical.OriginBeamControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarStrongInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcScalarStrongTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



variable {X Y U : Ω → ℝ}
local notation "μ" => (P : Measure Ω)

theorem Pilot.square_rate (h : Pilot P X Y g)
    (hX : SquareBound μ (fun z => X z-Y z) R) :
    |(∫ z, X z^2 ∂μ) - g^2| ≤ 3*g*R := by
  have hy : SquareBound μ Y g := by
    refine ⟨h.positive.le,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs]
    exacts [h.second,h.value.le]
  obtain ⟨hi,h₁⟩ := hX.multiply h.size (h.int.sub h.leading) h.int
  obtain ⟨hj,h₂⟩ := hX.multiply hy (h.int.sub h.leading) h.leading
  have he : (fun z => X z^2) = fun z =>
      (X z-Y z)*X z+((X z-Y z)*Y z+Y z^2) := by
    ext z
    ring
  rw [he,integral_add hi (by exact hj.add h.second),integral_add hj h.second,h.value,← add_assoc,
    add_sub_cancel_right]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem fifth_budget {ℓ : ℝ} (p : Fit N A θ) (ht : 100000 ≤ root N)
    (hs : Small (root N) g ℓ) (h₁ : 1 ≤ A*g^2) (h₂ : g^2*N ≤ 64) :
    root N*(beamRate A*(g*ℓ^2)^2)/16 ≤ g/10000/root N^5 ∧
      3*root N^(-200:ℤ) ≤ g/10000/root N^5 := by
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
  have h₈ : t^40*100000 ≤ t^50 :=
    (mul_le_mul_of_nonneg_left ht (by unfold t;positivity : 0 ≤ t^40)).trans
      ((by unfold t;ring : t^40*root N=t^41).trans_le (pow_le_pow_right₀ hs.unit (by decide)))
  have h₉ : 100000 ≤ t^145 := ht.trans (le_self_pow₀ hs.unit (by decide))
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < root N^5)]
    have he := mul_le_mul_of_nonneg_right h₇ (show 0 ≤ root N^5 by positivity)
    unfold t at *
    linarith only [he,mul_le_mul_of_nonneg_left h₈ (sq_nonneg g),
      mul_le_mul_of_nonneg_left h₅ hg.le,hg]
  · change 3*t^(-(↑(200:ℕ)):ℤ) ≤ _
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv]
    change 3/t^200 ≤ g/10000/t^5
    have hh := mul_le_mul h₄ h₉ (by norm_num)
      (by unfold t; positivity : 0 ≤ g*t^50)
    rw [mul_assoc,← pow_add] at hh
    have ht' : 0 < t := hu
    rw [show g/10000/t^5=g/(10000*t^5) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t^5 by positivity),
      show 0 ≤ t^5 by positivity]

end Shot
end Gauge
end Critical.Shield.Method.Vary
