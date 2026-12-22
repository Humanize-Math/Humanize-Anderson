import PaperAlignment.PowerConvex

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
def surfaceEven (d : ℕ) (F : UnitTorus → ℝ) : ℝ := (eLpNorm F (↑(order d)) ν).toReal

theorem surfaceEven_nonneg (F : UnitTorus → ℝ) : 0 ≤ surfaceEven d F := ENNReal.toReal_nonneg

theorem memEven {F : UnitTorus → ℝ} (h : Continuous F) : MemLp F (↑(order d)) ν :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem surfaceEven_pow {F : UnitTorus → ℝ} (h : Continuous F) :
    surfaceEven d F ^ (order d) = ∫ x, F x ^ (order d) := by
  have hh : MemLp F (((order d):ℕ):ℝ≥0∞) ν := memEven d h
  have hx := hh.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast (order_pos d).ne') (ENNReal.natCast_ne_top _)
  have he := congrArg (fun c : ℝ≥0∞ => c.toReal^(order d)) hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at he
  have ha : 0 ≤ ∫ z, ‖F z‖^(order d) ∂ν := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (by exact_mod_cast (order_pos d).ne' : (((order d):ℕ):ℝ) ≠ 0),Real.rpow_one] at he
  simpa only [surfaceEven,Nat.cast_ofNat,Real.norm_eq_abs,Even.pow_abs (order_even d)] using he

theorem surfaceEven_scale {F : UnitTorus → ℝ} (h : Continuous F) (ha : 0 ≤ a) :
    surfaceEven d (fun x => a*F x) = a*surfaceEven d F := by
  apply (pow_left_inj₀ (surfaceEven_nonneg d _) (mul_nonneg ha (surfaceEven_nonneg d _)) ((order_pos d).ne')).mp
  rw [surfaceEven_pow d (continuous_const.mul h),mul_pow,surfaceEven_pow d h]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem surfaceEven_add {F G : UnitTorus → ℝ} (h : Continuous F) (h' : Continuous G) :
    surfaceEven d (fun x => F x + G x) ≤ surfaceEven d F + surfaceEven d G := by
  have ha := eLpNorm_add_le h.aestronglyMeasurable h'.aestronglyMeasurable
    (μ := ν) (by exact_mod_cast (show 1 ≤ order d from order_pos d) : (1:ℝ≥0∞) ≤ (↑(order d)))
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(memEven d h).eLpNorm_ne_top,(memEven d h').eLpNorm_ne_top⟩) ha
  rwa [ENNReal.toReal_add (memEven d h).eLpNorm_ne_top (memEven d h').eLpNorm_ne_top] at hh

theorem surfaceEven_mono {F G : UnitTorus → ℝ} (h : Continuous G) (hf : ∀ x, 0 ≤ F x)
    (hle : ∀ x, F x ≤ G x) : surfaceEven d F ≤ surfaceEven d G := by
  refine ENNReal.toReal_mono (memEven d h).eLpNorm_ne_top (eLpNorm_mono fun x => ?_)
  rw [Real.norm_of_nonneg (hf x),Real.norm_of_nonneg ((hf x).trans (hle x))]
  exact hle x

def costEven (d : ℕ) (s κ : ℝ) (u : UV) := surfaceEven d (fun x => W x s κ u)

theorem costEven_pow (s κ : ℝ) (u : UV) :
    costEven d s κ u ^ (order d) = ∫ x, W x s κ u ^ (order d) := surfaceEven_pow d (W_cts _ _ _)

theorem costEven_nn (s κ : ℝ) (u : UV) : 0 ≤ costEven d s κ u := surfaceEven_nonneg d _

theorem costEven_add (s κ : ℝ) (u v : UV) :
    costEven d s κ (u+v) ≤ costEven d s κ u + costEven d s κ v := by
  exact (surfaceEven_mono d ((W_cts s κ u).add (W_cts s κ v)) (fun x => W_nn x _ _ _)
    (fun x => W_add x s κ u v)).trans (surfaceEven_add d (W_cts _ _ _) (W_cts _ _ _))

theorem costEven_mono {u v : UV} (h : ∀ᵐ y ∂ν, ‖u y‖ ≤ ‖v y‖) : costEven d s κ u ≤ costEven d s κ v :=
  surfaceEven_mono d (W_cts _ _ _) (fun x => W_nn x _ _ _) (fun x => W_mono x s κ h)


open Pulse Screen.CutHeat Method.MeanPath

theorem costEven_heat (s κ : ℝ) (ht : 0 ≤ t) (u : UV) :
    costEven d s κ (torusFourierHeat t ht u) ≤ costEven d s κ u := by
  let c := Real.sqrt t
  let shift (y : Coordinates 4) := torusProjection4 1 (c • y)
  let T (y : Coordinates 4) := torusTranslationIsometry (shift y) u
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have hd : Continuous shift := hp.comp (continuous_const.smul continuous_id)
  have hi : Integrable T heatLaw := integrable_of_constant_norm
    ((continuous_unitTorusTranslation u).comp hd)
    (B := ‖u‖) fun y => LinearIsometryEquiv.norm_map _ _
  have he : (∫ y, T y ∂heatLaw) = torusFourierHeat t ht u := by
    have hh := heat_average c u
    simpa only [show c^2 = t from Real.sq_sqrt ht] using hh
  let F : Field := ⟨fun x => (W x s κ u:ℂ),Complex.continuous_ofReal.comp (W_cts s κ u)⟩
  have hb (x : UnitTorus) : ‖W x s κ u ^ (order d)‖ ≤ ‖F‖^(order d) := by
    have hx : W x s κ u ≤ ‖F‖ := by
      refine le_trans (le_of_eq ?_) (F.norm_coe_le_norm x)
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (W_nn x s κ u)) |>.symm
    rw [Real.norm_of_nonneg (by first | positivity | exact pow_nonneg (W_nn _ _ _ _) _)]
    exact pow_le_pow_left₀ (W_nn _ _ _ _) hx _
  have hj : Integrable (fun z : UnitTorus × Coordinates 4 =>
      W (z.1-shift z.2) s κ u ^ (order d)) ((ν).prod heatLaw) :=
    (integrable_const (‖F‖^(order d))).mono' (((W_cts s κ u).comp
      (continuous_fst.sub (hd.comp continuous_snd))).pow (order d)).aestronglyMeasurable
      (.of_forall fun _ => hb _)
  have hw (x : UnitTorus) :
      W x s κ (torusFourierHeat t ht u) ^ (order d) ≤
      ∫ y, W (x-shift y) s κ u ^ (order d) ∂heatLaw := by
    rw [← he,W,← ContinuousLinearMap.integral_comp_comm _ hi]
    let L := Decay.weight (radial x s κ)
    have hh := L.integrable_comp hi
    have hm (y) : ‖L (T y)‖ = W (x-shift y) s κ u := W_shift _ _ _ _ _
    have hl : Integrable (fun y => ‖L (T y)‖^(order d)) heatLaw := by
      simp_rw [hm]
      exact (integrable_const (‖F‖^(order d))).mono' (((W_cts s κ u).comp
        (continuous_const.sub hd)).pow (order d)).aestronglyMeasurable (.of_forall fun _ => hb _)
    simp_rw [←hm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) (order d)).trans
      ((convexOn_pow (order d)).map_integral_le (continuous_id.pow (order d)).continuousOn
        isClosed_Ici (.of_forall fun _ => norm_nonneg _) hh.norm hl)
  refine le_of_pow_le_pow_left₀ ((order_pos d).ne') (costEven_nn d _ _ _) ?_
  rw [costEven_pow]
  refine (integral_mono (ci ((W_cts _ _ _).pow (order d))) hj.integral_prod_left hw).trans_eq ?_
  change (∫ x, ∫ y, W (x-shift y) s κ u ^ (order d) ∂heatLaw ∂ν) = _
  rw [integral_integral_swap hj]
  have hz (y : Coordinates 4) : (∫ x, W (x-shift y) s κ u ^ (order d) ∂ν) = costEven d s κ u ^ (order d) := by
    rw [costEven_pow]
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=ν) (fun x => W x s κ u ^ (order d)) (-shift y)
  simp_rw [hz]
  simp

end Critical.Shield.Spatial.Quartic


