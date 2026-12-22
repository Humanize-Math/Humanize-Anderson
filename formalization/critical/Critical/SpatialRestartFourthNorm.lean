import Critical.SpatialRestartFourthGrowth

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def four (F : UnitTorus → ℝ) : ℝ := (eLpNorm F 4 ν).toReal

theorem four_nonneg (F : UnitTorus → ℝ) : 0 ≤ four F := ENNReal.toReal_nonneg

theorem mem {F : UnitTorus → ℝ} (h : Continuous F) : MemLp F 4 ν :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem four_pow {F : UnitTorus → ℝ} (h : Continuous F) :
    four F ^ 4 = ∫ x, F x ^ 4 := by
  have hh : MemLp F ((4:ℕ):ℝ≥0∞) ν := by norm_num; exact mem h
  have hx := hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
  have he := congrArg (fun c : ℝ≥0∞ => c.toReal^4) hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at he
  have ha : 0 ≤ ∫ z, ‖F z‖^4 ∂ν := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (by norm_num : ((4:ℕ):ℝ) ≠ 0),Real.rpow_one] at he
  simpa only [four,Nat.cast_ofNat,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using he

theorem four_scale {F : UnitTorus → ℝ} (h : Continuous F) (ha : 0 ≤ a) :
    four (fun x => a*F x) = a*four F := by
  apply (pow_left_inj₀ (four_nonneg _) (mul_nonneg ha (four_nonneg _)) (by decide : (4:ℕ) ≠ 0)).mp
  rw [four_pow (continuous_const.mul h),mul_pow,four_pow h]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem four_add {F G : UnitTorus → ℝ} (h : Continuous F) (h' : Continuous G) :
    four (fun x => F x + G x) ≤ four F + four G := by
  have ha := eLpNorm_add_le h.aestronglyMeasurable h'.aestronglyMeasurable
    (μ := ν) (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(mem h).eLpNorm_ne_top,(mem h').eLpNorm_ne_top⟩) ha
  rwa [ENNReal.toReal_add (mem h).eLpNorm_ne_top (mem h').eLpNorm_ne_top] at hh

theorem four_mono {F G : UnitTorus → ℝ} (h : Continuous G) (hf : ∀ x, 0 ≤ F x)
    (hle : ∀ x, F x ≤ G x) : four F ≤ four G := by
  refine ENNReal.toReal_mono (mem h).eLpNorm_ne_top (eLpNorm_mono fun x => ?_)
  rw [Real.norm_of_nonneg (hf x),Real.norm_of_nonneg ((hf x).trans (hle x))]
  exact hle x

theorem W_cts (s κ : ℝ) (u : UV) : Continuous (fun x => W x s κ u) := by
  have he (x : UnitTorus) : W x s κ u = W 0 s κ (torusTranslationIsometry (-x) u) := by
    rw [W_shift,zero_sub,neg_neg]
  simp_rw [he]
  exact ((Decay.weight (radial 0 s κ)).continuous.comp
    ((continuous_unitTorusTranslation u).comp continuous_neg)).norm

def cost (s κ : ℝ) (u : UV) := four (fun x => W x s κ u)

theorem cost_pow (s κ : ℝ) (u : UV) :
    cost s κ u ^ 4 = ∫ x, W x s κ u ^ 4 := four_pow (W_cts _ _ _)

theorem cost_nn (s κ : ℝ) (u : UV) : 0 ≤ cost s κ u := four_nonneg _

theorem cost_add (s κ : ℝ) (u v : UV) :
    cost s κ (u+v) ≤ cost s κ u + cost s κ v := by
  exact (four_mono ((W_cts s κ u).add (W_cts s κ v)) (fun x => W_nn x _ _ _)
    (fun x => W_add x s κ u v)).trans (four_add (W_cts _ _ _) (W_cts _ _ _))

theorem cost_mono {u v : UV} (h : ∀ᵐ y ∂ν, ‖u y‖ ≤ ‖v y‖) : cost s κ u ≤ cost s κ v :=
  four_mono (W_cts _ _ _) (fun x => W_nn x _ _ _) (fun x => W_mono x s κ h)

end Critical.Shield.Spatial.Quartic
