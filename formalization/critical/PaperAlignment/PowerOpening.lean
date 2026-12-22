import PaperAlignment.PowerJacket
import PaperAlignment.PowerStack

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {hG : matrixCube G (1/8)} {u : UV}
theorem stack_monoEven {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
    (hij : i ≤ j) : massP (order eP) (F i) ≤ massP (order eP) (F j) := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [←h.read k]
    exact (P k).contractEven eP _

theorem read_monoEven (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (hij : i ≤ j) :
    massP (order eP) (reads hG u t i) ≤ massP (order eP) (reads hG u t j) := by
  obtain ⟨_,_,h⟩ := stack_exists hG t
  exact stack_monoEven eP (h u) hij

def initialFeeEven (o : Optic Z β) (C : ℝ) :=
  (16*o.C*C)^(order eP) * volumeFee o.κ o.hk

theorem initialFeeEven_nn (o : Optic Z β) (C : ℝ) : 0 ≤ initialFeeEven eP o C :=
  mul_nonneg ((order_even eP).pow_nonneg _) (volumeFee_pos _ _).le

theorem read_topEven (o : Optic Z β)
    (ht : Small (Real.exp t)) (hv : ‖u‖ ≤ C*Real.exp t^2) :
    massP (order eP) (reads hG u t 2) ≤ initialFeeEven eP o C * Real.exp t^4 := by
  let w := Real.exp t
  have hw : 0 < w := Real.exp_pos _
  have hs : stage t 2 = w^2/16 := by
    unfold stage w
    rw [two_mul,Real.exp_add]
    ring
  have hl := o.smooth ht o.hk (le_max_left _ _)
  have he (x : UnitTorus) : ‖reads hG u t 2 x‖^(order eP) ≤ (o.C/stage t 2)^(order eP) * W x w o.κ u^(order eP) := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hl.observe hG (stage_pos t 2) (stage_le _ _) x u) (order eP)
  have hi : Integrable (fun x => (o.C/stage t 2)^(order eP) * W x w o.κ u^(order eP)) ν := (ci ((W_cts w o.κ u).pow (order eP))).const_mul ((o.C/stage t 2)^(order eP))
  have hh : massP (order eP) (reads hG u t 2) ≤ _ := integral_mono (ci (by fun_prop)) hi he
  change _ ≤ ∫ x, (o.C/stage t 2)^(order eP) * W x w o.κ u^(order eP) at hh
  rw [integral_const_mul,←costEven_pow] at hh
  have hu := domain_feeEven eP ht o.hk le_rfl hv
  refine hh.trans ((mul_le_mul_of_nonneg_left hu ((order_even eP).pow_nonneg _ : 0 ≤ (o.C/stage t 2)^(order eP))).trans_eq ?_)
  rw [hs,initialFeeEven]
  change (o.C/(w^2/16))^(order eP) * (volumeFee o.κ o.hk * (C*w^2)^(order eP) * w^4) =
    (16*o.C*C)^(order eP) * volumeFee o.κ o.hk * w^4
  rw [←mul_assoc, ←mul_assoc, mul_right_comm _ (volumeFee _ _), ←mul_pow,
      show o.C/(w^2/16)*(C*w^2) = 16*o.C*C by field_simp; ring]

theorem integratedEven {F : Field} {K L : ℝ} {p q : UnitTorus → ℝ}
    {U E : UnitTorus → ℝ} (hE : Continuous E)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hu : ∀ x, U x ^ (order eP) ≤ C/s^4*weighted a x f (order eP))
    (hp : ∀ x, p x^(order eP) ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (h₁ : ∀ x, ‖F x‖ ≤ L*p x*U x+E x) :
    massP (order eP) F ≤ 2^(order eP)*surfaceEven eP E^(order eP) + 2^(order eP)*L^(order eP)*C*K*massP (order eP) f := by
  let c := 2^(order eP)*L^(order eP)*(C/s^4)
  have hl := (order_even eP).pow_nonneg L
  have hc : 0 ≤ c := by unfold c; positivity
  have hw := (weighted_fubiniEven eP hm ha f).1
  have hh (x : UnitTorus) : ‖F x‖^(order eP) ≤ 2^(order eP)*E x^(order eP) + c*(q x * weighted a x f (order eP)) := by
    have hq : 0 ≤ q x := (show 0 ≤ p x ^ (order eP) from (order_even eP).pow_nonneg _).trans (hp x)
    have h := (pow_le_pow_left₀ (norm_nonneg _) (h₁ x) (order eP)).trans (sumEven eP _ _)
    have hd := mul_le_mul (hp x) (hu x) ((order_even eP).pow_nonneg _) hq
    have h' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2^(order eP)*L^(order eP))
    unfold c
    rw [mul_pow,mul_pow] at h
    linarith only [h,h']
  have hb : Integrable (fun x => 2^(order eP)*E x^(order eP)) ν := ci (by fun_prop)
  have h := integral_mono (ci (by fun_prop)) (hb.add (hw.const_mul c)) hh
  change massP (order eP) F ≤ ∫ x, 2^(order eP)*E x^(order eP) + c*(q x * weighted a x f (order eP)) at h
  rw [integral_add hb (hw.const_mul c),integral_const_mul,integral_const_mul] at h
  rw [surfaceEven_pow eP hE]
  refine h.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (weighted_leEven eP hm ha f hz) hc).trans_eq ?_
  unfold c
  field_simp
  ring

theorem jacket_boundEven (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 < B) (hb : ∀ x, (∫ y, window a x y) ≤ B*s^4) (κ : ℝ) (u : UV) :
    surfaceEven eP (jacket s κ a u) ≤ (1+B/tax κ) * costEven eP s κ u := by
  have hh := costEven_nn eP s κ u
  have ht := tax_pos κ
  refine le_of_pow_le_pow_left₀ ((order_pos eP).ne') (by positivity)
    ((jacket_surfaceEven eP hs ha hB hb κ u).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity : 0 ≤ B / tax κ)
    (le_add_of_nonneg_left zero_le_one) (eP+2)).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by unfold order;omega))) (by positivity)

theorem jacketsEven (o : Optic Z β) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s t : ℝ} {i : ℕ}, stepRadius t i ≤ s →
      ∀ κ u, surfaceEven eP (jacket s κ (slope o t i) u) ≤ (1+B/tax κ)*costEven eP s κ u := by
  obtain ⟨B,hB,hb⟩ := window_mass o.hi
  refine ⟨B,hB,?_⟩
  intro s t i hs κ u
  have hp := step_pos t i
  have hpos := hp.trans_le hs
  have ha := (slope_pos o t i).le
  refine jacket_boundEven eP hpos ha hB (fun x => ?_) κ u
  have hc : Continuous (window (slope o t i) x) := by unfold window; fun_prop
  have hc' : Continuous (window (o.ξ/(6*s)) x) := by unfold window; fun_prop
  refine (integral_mono (ci hc) (ci hc') fun y => ?_).trans (hb hpos x)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_left o.hi.le (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num))))
    dist_nonneg)

end Critical.Shield.Spatial.Quartic


