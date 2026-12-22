import Critical.AnnulusPowerFees

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {hG : matrixCube G (1/8)} {u : UV}
theorem stack_mono16 {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
    (hij : i ≤ j) : mass16 (F i) ≤ mass16 (F j) := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [←h.read k]
    exact (P k).contract16 _

theorem read_mono16 (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (hij : i ≤ j) :
    mass16 (reads hG u t i) ≤ mass16 (reads hG u t j) := by
  obtain ⟨_,_,h⟩ := stack_exists hG t
  exact stack_mono16 (h u) hij

def initialFee16 (o : Optic Z β) (C : ℝ) :=
  (16*o.C*C)^16 * volumeFee o.κ o.hk

theorem initialFee16_nn (o : Optic Z β) (C : ℝ) : 0 ≤ initialFee16 o C :=
  mul_nonneg (by positivity) (volumeFee_pos _ _).le

theorem read_top16 (o : Optic Z β)
    (ht : Small (Real.exp t)) (hv : ‖u‖ ≤ C*Real.exp t^2) :
    mass16 (reads hG u t 2) ≤ initialFee16 o C * Real.exp t^4 := by
  let w := Real.exp t
  have hw : 0 < w := Real.exp_pos _
  have hs : stage t 2 = w^2/16 := by
    unfold stage w
    rw [two_mul,Real.exp_add]
    ring
  have hl := o.smooth ht o.hk (le_max_left _ _)
  have he (x : UnitTorus) : ‖reads hG u t 2 x‖^16 ≤ (o.C/stage t 2)^16 * W x w o.κ u^16 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hl.observe hG (stage_pos t 2) (stage_le _ _) x u) 16
  have hi : Integrable (fun x => (o.C/stage t 2)^16 * W x w o.κ u^16) ν := (ci ((W_cts w o.κ u).pow 16)).const_mul ((o.C/stage t 2)^16)
  have hh : mass16 (reads hG u t 2) ≤ _ := integral_mono (ci (by fun_prop)) hi he
  change _ ≤ ∫ x, (o.C/stage t 2)^16 * W x w o.κ u^16 at hh
  rw [integral_const_mul,←cost16_pow] at hh
  have hu := domain_fee16 ht o.hk le_rfl hv
  refine hh.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (o.C/stage t 2)^16)).trans_eq ?_)
  rw [hs,initialFee16]
  change (o.C/(w^2/16))^16 * (volumeFee o.κ o.hk * (C*w^2)^16 * w^4) =
    (16*o.C*C)^16 * volumeFee o.κ o.hk * w^4
  field_simp
  ring

end Critical.Shield.Spatial.Quartic
