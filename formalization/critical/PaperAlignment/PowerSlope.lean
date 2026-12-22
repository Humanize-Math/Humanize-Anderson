import PaperAlignment.PowerBoundary
import PaperAlignment.PowerSchedule

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem costEven_increasing {w s κ : ℝ} (hs : 0 < s) (h : s ≤ w) (hk : 0 ≤ κ) (v : UV) :
    costEven eP s κ v ≤ costEven eP w κ v := by
  refine surfaceEven_mono eP (W_cts w κ v) (fun _ => W_nn _ _ _ _) (fun x => ?_)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) v,
    torusMultiplication_coe (unitTorusExponentialWeight (radial x w κ)) v] with y ha hb
  rw [Decay.weight,Decay.weight,ha,hb,norm_mul,norm_mul]
  change ‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖v y‖ ≤
    ‖(Real.exp (-screeningDistanceWeight x w κ y):ℂ)‖ * ‖v y‖
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (radius16_weight hs h hk x y)))
    (norm_nonneg _)


def fieldEven (f : Field) := surfaceEven eP (fun x => ‖f x‖)

theorem fieldEven_nn (f : Field) : 0 ≤ fieldEven eP f := surfaceEven_nonneg eP _

theorem fieldEven_pow (f : Field) : fieldEven eP f ^ (order eP) = massP (order eP) f :=
  surfaceEven_pow eP (by fun_prop)

theorem fieldEven_next (o : Optic Z β)
    (v : UnitTorusDomain) (hG : matrixCube G (1/8)) (hs : Small (width t i)) :
    fieldEven eP (reads hG v t (i+1)) ≤ fieldEven eP (reads hG v t i) +
      (6*o.C) * costEven eP (width t i) o.ξ ((matrixHeat G hG).D v) := by
  let P := matrixHeat G hG
  let f := reads hG v t i
  let g := reads hG v t (i+1)
  let V := P.D v
  have ht := stage_pos t i
  have h₀ : stage t i ≤ width t i ^ 2 := by rw [width_sq]; linarith
  have h₁ : stage t i / (4:ℝ)^1 = stage t (i+1) := by rw [stage,stage,pow_succ];ring
  have hx := point_slice (hG:=hG) (v:=V) (o.smooth hs o.hi (le_max_right _ _)) 1 ht h₀
  have he : green P (stage t i) V - green P (stage t (i+1)) V =
      heat P (stage t (i+1)) v - heat P (stage t i) v := by
    have hu := Fourth.fundamental P ht v
    have hv := Fourth.fundamental P (stage_pos t (i+1)) v
    unfold V
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm,← hu,← hv]
  rw [h₁,he] at hx
  let a := fun x => ‖f x‖
  let b := fun x => 6*o.C*W x (width t i) o.ξ V
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := continuous_const.mul (W_cts _ _ _)
  have hc : surfaceEven eP (fun x => ‖g x‖) ≤ surfaceEven eP (fun x => a x + b x) := by
    refine ENNReal.toReal_mono (memEven eP (ha.add hb)).eLpNorm_ne_top (eLpNorm_mono_ae ?_)
    filter_upwards [value_ae hG ht v,value_ae hG (stage_pos t (i+1)) v,hx,
      Lp.coeFn_sub (heat P (stage t (i+1)) v) (heat P (stage t i) v)] with x hy hz he' hsub
    rw [hsub,Pi.sub_apply,←hy,←hz,Nat.cast_one,one_mul] at he'
    have hd : ‖g x - f x‖ ≤ b x := he'
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine le_trans ?_ (Real.le_norm_self _)
    change ‖g x‖ ≤ ‖f x‖ + b x
    linarith only [norm_sub_norm_le (g x) (f x),hd]
  refine hc.trans ((surfaceEven_add eP ha hb).trans_eq ?_)
  rw [show surfaceEven eP b = 6*o.C*costEven eP (width t i) o.ξ V from
    surfaceEven_scale eP (W_cts _ _ _) (mul_nonneg (by norm_num) o.hc)]
  rfl



theorem powerEven_linear {x y c : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : x^(order eP) ≤ c * y^(order eP)) : x ≤ (1+c)*y := by
  refine le_of_pow_le_pow_left₀ ((order_pos eP).ne') (by positivity) ?_
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ (by linarith : 1 ≤ 1+c) ((order_pos eP).ne'))) (by positivity))

def lightEven (o : Optic Z β) := 1 + volumeFee o.ξ o.hi^(eP+2)
theorem lightEven_large (o : Optic Z β) : 1 ≤ lightEven eP o :=
  le_add_of_nonneg_right (pow_nonneg (volumeFee_pos _ _).le _)

theorem localEven (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (hs : Small (width t i)) :
    costEven eP (width t i) o.ξ v ≤ (width t i)^2 *
      (lightEven eP o * fieldEven eP (reads hG v t i) + costEven eP (width t i) o.ξ ((matrixHeat G hG).D v)) := by
  let s := width t i
  let α := matrixHeat G hG
  let V := α.D v
  let f := reads hG v t i
  have ht := stage_pos t i
  have hp := hs.pos
  have hx : stage t i ≤ s^2 := by rw [show s^2 = 2*stage t i from width_sq t i]; linarith
  have hc : costEven eP s o.ξ (heat α (stage t i) v) ≤ s^2 * (lightEven eP o * fieldEven eP f) := by
    have he : l2 f = heat α (stage t i) v := Lp.ext ((l2_ae _).trans (value_ae hG ht v))
    rw [← he,mul_comm (s^2),← div_le_iff₀ (sq_pos_of_pos hp)]
    have hvol := volumeFee_pos o.ξ o.hi
    exact powerEven_linear eP (by positivity : 0 ≤ volumeFee o.ξ o.hi ^(eP+2)) (fieldEven_nn eP _)
      (by rw [fieldEven_pow];exact free_costEven eP hs o.hi f)
  have he : costEven eP s o.ξ (green α (stage t i) V) ≤ s^2 * costEven eP s o.ξ V := by
    unfold costEven
    rw [←surfaceEven_scale eP (W_cts _ _ _) (sq_nonneg _)]
    refine surfaceEven_mono eP (continuous_const.mul (W_cts _ _ _)) (fun _ => W_nn _ _ _ _) ?_
    intro x
    rw [show s^2 = 2*stage t i from width_sq t i]
    exact (o.smooth hs o.hi (le_max_right _ _)).free hG ht hx x V
  have h := costEven_add eP s o.ξ (heat α (stage t i) v) (green α (stage t i) V)
  change costEven eP s o.ξ v ≤ s^2 * (lightEven eP o * fieldEven eP f + costEven eP s o.ξ V)
  rw [mul_add]
  simpa only [V,← Fourth.fundamental α ht v] using h.trans (add_le_add hc he)

end Critical.Shield.Spatial.Quartic


