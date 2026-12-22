import Critical.AnnulusPowerTaper

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highTouchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




def surface16 (f : Field) := sixteen (fun x => ‖f x‖)

theorem surface16_nn (f : Field) : 0 ≤ surface16 f := sixteen_nonneg _

theorem surface16_pow (f : Field) : surface16 f ^ 16 = mass16 f :=
  sixteen_pow (by fun_prop)

theorem surface16_next (o : Optic Z β)
    (v : UnitTorusDomain) (hG : matrixCube G (1/8)) (hs : Small (width t i)) :
    surface16 (reads hG v t (i+1)) ≤ surface16 (reads hG v t i) +
      (6*o.C) * cost16 (width t i) o.ξ ((matrixHeat G hG).D v) := by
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
  have hc : sixteen (fun x => ‖g x‖) ≤ sixteen (fun x => a x + b x) := by
    refine ENNReal.toReal_mono (mem16 (ha.add hb)).eLpNorm_ne_top (eLpNorm_mono_ae ?_)
    filter_upwards [value_ae hG ht v,value_ae hG (stage_pos t (i+1)) v,hx,
      Lp.coeFn_sub (heat P (stage t (i+1)) v) (heat P (stage t i) v)] with x hy hz he' hsub
    rw [hsub,Pi.sub_apply,←hy,←hz,Nat.cast_one,one_mul] at he'
    have hd : ‖g x - f x‖ ≤ b x := he'
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine le_trans ?_ (Real.le_norm_self _)
    change ‖g x‖ ≤ ‖f x‖ + b x
    linarith only [norm_sub_norm_le (g x) (f x),hd]
  refine hc.trans ((sixteen_add ha hb).trans_eq ?_)
  rw [show sixteen b = 6*o.C*cost16 (width t i) o.ξ V from
    sixteen_scale (W_cts _ _ _) (mul_nonneg (by norm_num) o.hc)]
  rfl

end Critical.Shield.Spatial.Quartic
