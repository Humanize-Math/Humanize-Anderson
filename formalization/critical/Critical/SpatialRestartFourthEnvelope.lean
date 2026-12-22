import Critical.SpatialRestartFourthKernelSq

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem envelope_energy_aux (hs : Small s) (hk : 0 < κ) (h : Smooth s κ C)
    (hB : 0 < B) (hb : (∫ z, window (κ/(6*s)) x z) ≤ B*s^4)
    (hG : matrixCube G (1/8)) (f : Field) :
    (envelope (κ/(6*s)) 0 (value hG (sq_pos_of_pos hs.pos) (l2 f)) x)^4 ≤
      C^4 * B / s^4 * weighted (κ/(6*s)) x f 4 := by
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
  have hw := weighted_sq a x f (by positivity) hb
  refine (pow_le_pow_left₀ (env_nn ha le_rfl hf x) he 4).trans ?_
  rw [mul_pow,show (Real.sqrt (weighted a x f 2))^4 =
    (weighted a x f 2)^2 by rw [show (4:ℕ)=2*2 by decide, pow_mul,
      Real.sq_sqrt (weighted_nn _ _ _ _)]]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (C/s^2)^4)).trans_eq ?_
  change _ = _ * weighted a x f 4
  field_simp
  ring

theorem read_after (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (i : ℕ) :
    readHeat hG u t i =
      value hG (sq_pos_of_pos (step_pos t i)) (l2 (reads hG u t (i+1))) := by
  let F : Field := ⟨_, value_continuous hG (sq_pos_of_pos (step_pos t i))
    (l2 (reads hG u t (i+1)))⟩
  have he : l2 F = heat (matrixHeat G hG) (stepRadius t i ^ 2)
      (l2 (reads hG u t (i+1))) :=
    Lp.ext ((l2_ae _).trans (value_ae hG (sq_pos_of_pos (step_pos t i)) _))
  have he' : reads hG u t i = F := by
    apply coef_ext
    intro k
    rw [read_repr,coef,he,heat_repr _ (sq_pos_of_pos (step_pos t i))]
    change _ = (freeHeatSymbol _ (matrixSymbol G k) : ℂ) * coef (reads hG u t (i+1)) k
    rw [read_repr,show stage t i = stepRadius t i ^ 2 + stage t (i+1) by
      rw [step_sq,stage_eq]; change _ = _ + quarterTime t i; ring,
      symbol_add,mul_assoc]
  exact congrArg (fun f : Field => ⇑f) he'

theorem envelope_energy (o : Optic Z β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (u : UV)
      {t : ℝ} {i : ℕ}, Small (stepRadius t i) → ∀ x,
      (envelope (slope o t i) 0 (readHeat hG u t i) x)^4 ≤
        B / stepRadius t i ^ 4 * weighted (slope o t i) x (reads hG u t (i+1)) 4 := by
  obtain ⟨B,hB,hb⟩ := window_mass o.hi
  refine ⟨o.C^4 * B, by positivity, ?_⟩
  intro G hG u t i hs x
  rw [read_after]
  exact envelope_energy_aux hs o.hi (o.smooth hs o.hi (le_max_right _ _)) hB (hb hs.pos x) hG _

end Critical.Shield.Spatial.Quartic
