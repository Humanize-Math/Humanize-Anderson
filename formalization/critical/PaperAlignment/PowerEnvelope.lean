import PaperAlignment.PowerSchur

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
theorem envelope_energyEven_aux (hs : Small s) (hk : 0 < κ) (h : Smooth s κ C)
    (hB : 0 < B) (hb : (∫ z, window (κ/(6*s)) x z) ≤ B*s^4)
    (hG : matrixCube G (1/8)) (f : Field) :
    (envelope (κ/(6*s)) 0 (value hG (sq_pos_of_pos hs.pos) (l2 f)) x)^(order d) ≤
      C^(order d) * B^(d+1) / s^4 * weighted (κ/(6*s)) x f (order d) := by
  let a := κ/(6*s)
  let F : UnitTorus → ℂ := value hG (sq_pos_of_pos hs.pos) (l2 f)
  have hc := h.nn
  have hp := hs.pos
  have ha : 0 ≤ a := by unfold a; positivity
  have hf : ∃ K : ℝ, ∀ x, ‖F x‖ ≤ K :=
    ⟨‖(⟨F,value_continuous hG _ _⟩ : Field)‖,fun x => ContinuousMap.norm_coe_le_norm (⟨F,value_continuous hG _ _⟩ : Field) x⟩
  have he : envelope a 0 F x ≤ C/s^2 * Real.sqrt (weighted a x f 2) := by
    refine env_le fun y => ?_
    rw [add_zero]
    have hi := h.observe hG (sq_pos_of_pos hp) le_rfl y (l2 f)
    have hx : window a x y * W y s κ (l2 f) ≤ Real.sqrt (weighted a x f 2) :=
      Real.le_sqrt_of_sq_le (W_shell hs hk f x y)
    refine (mul_le_mul_of_nonneg_left hi (window_nn a x y)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hw := weighted_even d a x f (by positivity) hb
  refine (pow_le_pow_left₀ (env_nn ha le_rfl hf x) he (order d)).trans ?_
  rw [mul_pow,show (Real.sqrt (weighted a x f 2))^(order d) =
    (weighted a x f 2)^(d+2) by rw [show (order d)=2*(d+2) from rfl, pow_mul,
      Real.sq_sqrt (weighted_nn _ _ _ _)]]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (C/s^2)^(order d))).trans_eq ?_
  change _ = _ * weighted a x f (order d)
  rw [←mul_assoc]
  congr 1
  rw [div_pow,mul_pow,order,←pow_mul]
  have hid : s^(2*(2*(d+2))) = s^(4*(d+1))*s^4 := by
    rw [←pow_add]
    congr 1
    omega
  rw [hid,←pow_mul]
  field_simp
  ring

theorem envelope_energyEven (o : Optic Z β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (u : UV)
      {t : ℝ} {i : ℕ}, Small (stepRadius t i) → ∀ x,
      (envelope (slope o t i) 0 (readHeat hG u t i) x)^(order d) ≤
        B / stepRadius t i ^ 4 * weighted (slope o t i) x (reads hG u t (i+1)) (order d) := by
  obtain ⟨B,hB,hb⟩ := window_mass o.hi
  refine ⟨o.C^(order d) * B^(d+1), mul_nonneg ((order_even d).pow_nonneg o.C) (by positivity), ?_⟩
  intro G hG u t i hs x
  rw [read_after]
  exact envelope_energyEven_aux d hs o.hi (o.smooth hs o.hi (le_max_right _ _)) hB (hb hs.pos x) hG _


end Critical.Shield.Spatial.Quartic


