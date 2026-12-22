import Critical.AnnulusPowerEnergy

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def sixteen (F : UnitTorus → ℝ) : ℝ := (eLpNorm F 16 ν).toReal

theorem sixteen_nonneg (F : UnitTorus → ℝ) : 0 ≤ sixteen F := ENNReal.toReal_nonneg

theorem mem16 {F : UnitTorus → ℝ} (h : Continuous F) : MemLp F 16 ν :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sixteen_pow {F : UnitTorus → ℝ} (h : Continuous F) :
    sixteen F ^ 16 = ∫ x, F x ^ 16 := by
  have hh : MemLp F ((16:ℕ):ℝ≥0∞) ν := by norm_num; exact mem16 h
  have hx := hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
  have he := congrArg (fun c : ℝ≥0∞ => c.toReal^16) hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at he
  have ha : 0 ≤ ∫ z, ‖F z‖^16 ∂ν := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (by norm_num : ((16:ℕ):ℝ) ≠ 0),Real.rpow_one] at he
  simpa only [sixteen,Nat.cast_ofNat,Real.norm_eq_abs,Even.pow_abs (by decide : Even 16)] using he

theorem sixteen_scale {F : UnitTorus → ℝ} (h : Continuous F) (ha : 0 ≤ a) :
    sixteen (fun x => a*F x) = a*sixteen F := by
  apply (pow_left_inj₀ (sixteen_nonneg _) (mul_nonneg ha (sixteen_nonneg _)) (by decide : (16:ℕ) ≠ 0)).mp
  rw [sixteen_pow (continuous_const.mul h),mul_pow,sixteen_pow h]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem sixteen_add {F G : UnitTorus → ℝ} (h : Continuous F) (h' : Continuous G) :
    sixteen (fun x => F x + G x) ≤ sixteen F + sixteen G := by
  have ha := eLpNorm_add_le h.aestronglyMeasurable h'.aestronglyMeasurable
    (μ := ν) (by norm_num : (1:ℝ≥0∞) ≤ 16)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(mem16 h).eLpNorm_ne_top,(mem16 h').eLpNorm_ne_top⟩) ha
  rwa [ENNReal.toReal_add (mem16 h).eLpNorm_ne_top (mem16 h').eLpNorm_ne_top] at hh

theorem sixteen_mono {F G : UnitTorus → ℝ} (h : Continuous G) (hf : ∀ x, 0 ≤ F x)
    (hle : ∀ x, F x ≤ G x) : sixteen F ≤ sixteen G := by
  refine ENNReal.toReal_mono (mem16 h).eLpNorm_ne_top (eLpNorm_mono fun x => ?_)
  rw [Real.norm_of_nonneg (hf x),Real.norm_of_nonneg ((hf x).trans (hle x))]
  exact hle x

def cost16 (s κ : ℝ) (u : UV) := sixteen (fun x => W x s κ u)

theorem cost16_pow (s κ : ℝ) (u : UV) :
    cost16 s κ u ^ 16 = ∫ x, W x s κ u ^ 16 := sixteen_pow (W_cts _ _ _)

theorem cost16_nn (s κ : ℝ) (u : UV) : 0 ≤ cost16 s κ u := sixteen_nonneg _

theorem cost16_add (s κ : ℝ) (u v : UV) :
    cost16 s κ (u+v) ≤ cost16 s κ u + cost16 s κ v := by
  exact (sixteen_mono ((W_cts s κ u).add (W_cts s κ v)) (fun x => W_nn x _ _ _)
    (fun x => W_add x s κ u v)).trans (sixteen_add (W_cts _ _ _) (W_cts _ _ _))

theorem cost16_mono {u v : UV} (h : ∀ᵐ y ∂ν, ‖u y‖ ≤ ‖v y‖) : cost16 s κ u ≤ cost16 s κ v :=
  sixteen_mono (W_cts _ _ _) (fun x => W_nn x _ _ _) (fun x => W_mono x s κ h)

end Critical.Shield.Spatial.Quartic
