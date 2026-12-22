import Critical.AnnulusFreeGradientRecords

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open Tangent.FreeSum Real
open Room (columnAllowance radiusPrice scaledColumnPrice densityPrice baseVolume)

def gradientSize (N θ : ℝ) := localCap N (θ/8)

theorem gradient_allowance (S : Setup β) {κ : ℝ} (hk : 0 < κ) (C : ℝ) :
    ∀ᶠ D in atTop, columnAllowance S hk C D D ≤ D^3 := by
  let hk' := mul_pos (by norm_num : (0:ℝ) < 4) hk
  let c₀ := 4 * (Real.exp (4*κ) * Real.sqrt (Real.sqrt (baseVolume hk')))
  let c₁ := 4 * S.M * (Real.sqrt (Real.sqrt (densityPrice hk' C)) *
      Real.exp (3*(2*(4*κ)))^2 * radiusPrice S)
  filter_upwards [eventually_ge_atTop (c₀+c₁),eventually_ge_atTop (1:ℝ)] with D he hd
  have hc : 0 ≤ c₀ := by unfold c₀; positivity
  calc
    _ = c₀ * D + c₁ * D^2 := by unfold c₀ c₁ columnAllowance scaledColumnPrice; ring
    _ ≤ c₀ * D^2 + c₁ * D^2 := add_le_add
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) hc) le_rfl
    _ = (c₀+c₁) * D^2 := by ring
    _ ≤ D * D^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = D^3 := by ring

private theorem cell_upper (M : ℝ) (ht : 0 < θ) :
    ∀ᶠ N in atTop, 1 ≤ Real.log N ∧ cellPrice N M ≤ localCap N θ := by
  let D := 2*(|M|+1)
  have hd : 0 < D := by unfold D; positivity
  have h₁ := (isLittleO_log_rpow_atTop (show 0 < θ/4096 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))
  have h₂ := (tendsto_rpow_atTop (show 0 < θ/1024 by positivity)).eventually
    (eventually_ge_atTop (D^4))
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with N hl hb hn hs
  have hN := zero_lt_one.trans_le hn
  have hlog : Real.log N ≤ N^(θ/4096) := by
    simpa only [one_mul] using (div_le_iff₀ (show 0 < N^(θ/4096) by positivity)).mp hl
  have hu : 2*(|M*Real.log N|+1) ≤ D*N^(θ/4096) := by
    unfold D
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs)]
    linarith only [mul_le_mul_of_nonneg_left hlog (abs_nonneg M),hlog,hs]
  refine ⟨hs,(pow_le_pow_left₀ (by positivity) hu 4).trans ?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N^(θ/4096))^4)).trans_eq ?_
  unfold localCap
  rw [←Real.rpow_mul_natCast hN.le,←Real.rpow_add hN]
  congr 1
  push_cast
  ring

theorem gradient_budget (S : Setup β) (φ : UnitTorusMollifier)
    (hk : 0 < κ) (ht : 0 < θ) (C M : ℝ) :
    ∀ᶠ N in atTop, let D := gradientSize N θ
    100 ≤ N ∧ 1 ≤ Real.log N ∧ 2*φ.radius ≤ Real.exp (Real.log N / 100) ∧
    0 ≤ D ∧ decayPrice (div_pos hk (by norm_num : (0:ℝ) < 128)) ≤ N ∧
    columnAllowance S hk C D D ≤ D^3 ∧ decayVolume hk * D^3 ≤ localCap N θ/16 ∧
    cellPrice N M * D^3 ≤ localCap N θ/16 := by
  have hl : Tendsto (fun N => gradientSize N θ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < θ/8/512 by positivity)
  have he : Tendsto (fun N => Real.exp (Real.log N/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  filter_upwards [cell_upper M (by positivity : 0 < θ/8),eventually_ge_atTop (100:ℝ),
    he.eventually (eventually_ge_atTop (2*φ.radius)),hl.eventually (eventually_ge_atTop (16:ℝ)),
    hl.eventually (eventually_ge_atTop (decayVolume hk)),
    eventually_ge_atTop (decayPrice (div_pos hk (by norm_num : (0:ℝ) < 128))),
    hl.eventually (gradient_allowance S hk C)] with N hp hn hφ hd hv hc hg
  let D := gradientSize N θ
  have hd' : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 16).trans hd
  have hD := zero_le_one.trans hd'
  have hu : cellPrice N M ≤ D := hp.2
  have ha : D^8 = localCap N θ := by
    unfold D gradientSize localCap
    rw [←Real.rpow_mul_natCast ((by norm_num : (0:ℝ) ≤ 100).trans hn)]
    congr 1
    push_cast
    ring
  have hh : D*D^3 ≤ localCap N θ/16 := by
    rw [←ha,le_div_iff₀ (by norm_num : (0:ℝ)<16)]
    calc
      _ = D^4*16 := by ring
      _ ≤ D^4*D^4 := mul_le_mul_of_nonneg_left
        (hd.trans (le_self_pow₀ hd' (by decide))) (by positivity)
      _ = _ := by ring
  exact ⟨hn,hp.1,hφ,hD,hc,hg,(mul_le_mul_of_nonneg_right hv
    (pow_nonneg hD 3)).trans hh,(mul_le_mul_of_nonneg_right hu (pow_nonneg hD 3)).trans hh⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
