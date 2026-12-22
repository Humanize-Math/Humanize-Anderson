import Critical.SpatialRestartFourthTotal

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


def initialFee (o : Optic Z β) (C : ℝ) :=
  (16*o.C*C)^4 * volumeFee o.κ o.hk

theorem initialFee_nn (o : Optic Z β) (C : ℝ) : 0 ≤ initialFee o C :=
  mul_nonneg (by positivity) (volumeFee_pos _ _).le

theorem read_top (o : Optic Z β)
    (ht : Small (Real.exp t)) (hv : ‖u‖ ≤ C*Real.exp t^2) :
    mass (reads hG u t 2) ≤ initialFee o C * Real.exp t^4 := by
  let w := Real.exp t
  have hw : 0 < w := Real.exp_pos _
  have hs : stage t 2 = w^2/16 := by
    unfold stage w
    rw [two_mul,Real.exp_add]
    ring
  have hl := o.smooth ht o.hk (le_max_left _ _)
  have he (x : UnitTorus) : ‖reads hG u t 2 x‖^4 ≤ (o.C/stage t 2)^4 * W x w o.κ u^4 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hl.observe hG (stage_pos t 2) (stage_le _ _) x u) 4
  have hi : Integrable (fun x => (o.C/stage t 2)^4 * W x w o.κ u^4) ν := (ci ((W_cts w o.κ u).pow 4)).const_mul ((o.C/stage t 2)^4)
  have hh : mass (reads hG u t 2) ≤ _ := integral_mono (ci (by fun_prop)) hi he
  change _ ≤ ∫ x, (o.C/stage t 2)^4 * W x w o.κ u^4 at hh
  rw [integral_const_mul,←cost_pow] at hh
  have hu := domain_fee ht o.hk le_rfl hv
  refine hh.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (o.C/stage t 2)^4)).trans_eq ?_)
  rw [hs,initialFee]
  change (o.C/(w^2/16))^4 * (volumeFee o.κ o.hk * (C*w^2)^4 * w^4) =
    (16*o.C*C)^4 * volumeFee o.κ o.hk * w^4
  field_simp
  ring

theorem first_change (hG : matrixCube G (1/8)) (v : UV) (t : ℝ) :
    mass (diff (reads hG v t) 0) ≤ 130*mass (reads hG v t 2) := by
  have hh := mass_mix (reads hG v t 1) (-(reads hG v t 0))
  rw [show ∀ f, mass (-f) = mass f from
    fun f => by simp [mass]] at hh
  rw [diff,sub_eq_add_neg]
  refine hh.trans ?_
  linarith only [read_mono hG v t (by decide : 0 ≤ (2:ℕ)), read_mono hG v t (by decide : 1 ≤ (2:ℕ))]

end Critical.Shield.Spatial.Quartic
