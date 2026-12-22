import PaperAlignment.PowerNorm

/-! Scale-correct estimates for the initial term and all dyadic differences. -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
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
namespace Powers

def factorP (o : Optic Z β) := 2+6*o.C

theorem factorP_nn (o : Optic Z β) : 0 ≤ factorP o := by
  unfold factorP
  have hh := o.hc
  positivity

theorem mass_start (o : Optic Z β) (v : UnitTorusDomain) (hG : matrixCube G (1/8))
    (p : ℕ) (hs : Small (2*Real.exp t)) (hD : 0 ≤ D)
    (hu : ‖v.val‖ ≤ Real.exp t^2 * D) :
    massP (p+2) (reads hG v t 0) ≤ (factorP o * D)^(p+2) * (Real.exp t^2)^2 := by
  have hw := Real.exp_pos t
  have hr := hs.shrink hw (by linarith : Real.exp t ≤ 2*Real.exp t)
  have hc := o.hc
  refine massP_bound (v:=heat (matrixHeat G hG) (stage t 0) v)
    (value_ae hG (stage_pos t 0) v) (sq_nonneg _) ?_ ?_
  · refine .of_forall fun x => ?_
    have he := (o.smooth hr o.hk (le_max_left _ _)).observe hG
      (stage_pos t 0) (stage_le _ _) x v
    refine he.trans ?_
    rw [stage_top]
    exact (mul_le_mul_of_nonneg_left ((W_ceiling hr o.hk.le x v).trans hu)
      (by positivity : 0 ≤ o.C / Real.exp t^2)).trans
        ((by field_simp; ring : o.C/Real.exp t^2*(Real.exp t^2*D) = o.C*D).le.trans
        (mul_le_mul_of_nonneg_right (by unfold factorP; linarith) hD))
  refine (Fourth.heat_size _ _ _).trans (hu.trans ?_)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD
    (by unfold factorP;linarith)) (sq_nonneg _)

theorem mass_difference (o : Optic Z β) (v : UnitTorusDomain) (hG : matrixCube G (1/8))
    (p : ℕ) (hs : Small (width t i)) (hv : ‖(matrixHeat G hG).D v‖ ≤ D) :
    massP (p+2) (diff (reads hG v t) i) ≤ (factorP o * D)^(p+2) * (stage t i)^2 := by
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
  have hp := stage_pos t (i+1)
  have hc := o.hc
  have hD := (norm_nonneg _).trans hv
  refine massP_bound (v:=heat P (stage t (i+1)) v - heat P (stage t i) v) ?_ ht.le ?_ ?_
  · filter_upwards [value_ae hG ht v,value_ae hG hp v,
      Lp.coeFn_sub (heat P (stage t (i+1)) v) (heat P (stage t i) v)] with x hy hz hsub
    rw [hsub,Pi.sub_apply,←hy,←hz]
    rfl
  · filter_upwards [value_ae hG ht v,value_ae hG hp v,hx,
      Lp.coeFn_sub (heat P (stage t (i+1)) v) (heat P (stage t i) v)] with x hy hz he' hsub
    rw [hsub,Pi.sub_apply,←hy,←hz,Nat.cast_one,one_mul] at he'
    exact he'.trans (mul_le_mul (by unfold factorP; linarith)
      ((W_ceiling hs o.hi.le x V).trans hv) (W_nn _ _ _ _) (factorP_nn o))
  rw [← he]
  refine (norm_sub_le _ _).trans ((add_le_add (Fourth.green_size P ht V)
    (Fourth.green_size P hp V)).trans ?_)
  rw [← add_mul]
  have hle : stage t i + stage t (i+1) ≤ stage t i * factorP o := by
    unfold factorP
    linarith only [stage_mono t (Nat.le_succ i),mul_nonneg ht.le hc]
  rw [← mul_assoc]
  exact mul_le_mul hle hv (norm_nonneg _) (mul_nonneg ht.le (factorP_nn _))

end Powers
end Critical.Shield.Spatial.Quartic
