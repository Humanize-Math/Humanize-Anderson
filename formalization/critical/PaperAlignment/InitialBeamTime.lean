import Critical.OriginBeamControl

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q c : ℝ}
open Ward
open Wick

open Tangent.Origin
variable {E : Set Ω} {A : ℝ}

theorem primary_outside_at {δ : ℝ} (hd : 0 < δ) (hg : 0 < g) (he : MeasurableSet E)
    (hp : (μ).real Eᶜ ≤ Real.exp (-100*A)) (ha : 2/δ^2 ≤ A) :
    SquareBound μ (Eᶜ.indicator (primary φ W i g)) (δ*g) := by
  let F := primary φ W i g
  let v := Eᶜ.indicator (fun _ => (1:ℝ))
  have hi : SquareBound μ v (Real.exp (-50*A)) := by
    have hv (z) : ‖v z‖^2 = v z := by
      by_cases hz : z ∈ E <;> simp [v,hz]
    refine ⟨(Real.exp_pos _).le,?_,?_⟩ <;> simp_rw [hv]
    · exact (integrable_const _).indicator he.compl
    unfold v
    rw [integral_indicator he.compl,setIntegral_const,smul_eq_mul,mul_one,← Real.exp_nat_mul]
    exact hp.trans_eq (by congr 1;push_cast;ring)
  have hh : SquareBound μ (fun z => F z ^ 2) (2*g^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs,← pow_mul]
    · exact (primary_four φ W i g).1
    change (∫ z, primary φ W i g z ^ 4 ∂μ) ≤ _
    rw [(primary_four φ W i g).2]
    linarith only [sq_nonneg (g^2)]
  have heq (z) : ‖Eᶜ.indicator F z‖^2 = ‖v z‖ * ‖F z ^ 2‖ := by
    by_cases hz : z ∈ E <;> simp [v,hz,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (F z))]
  refine ⟨by positivity,?_,?_⟩ <;> unfold F at heq
  · simp_rw [heq]
    exact (hi.cross hh).1
  simp_rw [heq]
  have ht : Real.exp (-50*A) ≤ δ^2/2 := by
    have h₀ : 0 ≤ A := le_trans (by positivity) ha
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [(div_le_iff₀ (sq_pos_of_pos hd)).mp ha,
      mul_le_mul_of_nonneg_right (show A ≤ Real.exp (50*A) by
        linarith only [h₀,Real.add_one_le_exp (50*A)]) (sq_nonneg δ)]
  exact (hi.cross hh).2.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring))

end Critical.Trajectory.FirstContact.Outer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iniBeamTimeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance iniBeamTimeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



theorem power_budget_at {δ : ℝ} (hδ : 0 < δ) (hd : 10/δ ≤ root N) {ℓ : ℝ} (p : Fit N A θ) (ht : 100000 ≤ root N)
    (hs : Small (root N) g ℓ) (h₁ : 1 ≤ A*g^2) (h₂ : g^2*N ≤ 64) :
    root N*(beamRate A*(g*ℓ^2)^2)/16 ≤ δ*g ∧
      3*root N^(-200:ℤ) ≤ δ*g := by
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
  have hd' := (div_le_iff₀ hδ).mp hd
  have h₈ : t^35*10 ≤ δ*t^50 := by
    refine (mul_le_mul_of_nonneg_left hd' (by unfold t; positivity : 0 ≤ t^35)).trans ?_
    exact (by unfold t;ring : t^35*(root N*δ)=δ*t^36).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.unit (by decide)) hδ.le)
  have h₉ : 10 ≤ t^150*δ := hd'.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.unit (by decide)) hδ.le)
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₅ (mul_pos hδ hg).le
    unfold t at *
    linarith only [h₇,mul_le_mul_of_nonneg_left h₈ (sq_nonneg g),hh,mul_pos hδ hg]
  · change 3*t^(-(↑(200:ℕ)):ℤ) ≤ _
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,div_le_iff₀ (by unfold t; positivity)]
    have hh := mul_le_mul h₄ h₉ (by norm_num) (by unfold t; positivity : 0 ≤ g*t^50)
    rw [← mul_assoc,mul_assoc g,← pow_add] at hh
    linarith only [hh]

end Shot
end Gauge
end Critical.Shield.Method.Vary
