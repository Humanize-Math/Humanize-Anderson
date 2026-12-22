import Critical.TangentFlowModes


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowFormsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

/-! Only continuity of the tested unbounded row is needed. The
difference on that row is moved to the opposite wave by symmetry before
taking the slope. -/

theorem form_deriv {x y u v : ℝ → H} {x' y' : H}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hv : ContinuousAt v t)
    (hc : ∀ᶠ s in 𝓝 t, ⟪x t,v s⟫_ℂ = ⟪u t,y s⟫_ℂ) :
    HasDerivAt (fun s => ⟪x s,v s⟫_ℂ) (⟪x',v t⟫_ℂ + ⟪u t,y'⟫_ℂ) t := by
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hx).inner
    (hv.tendsto.mono_left nhdsWithin_le_nhds) (𝕜:=ℂ)
  have h₂ := (tendsto_const_nhds (x:=u t)).inner
    (hasDerivAt_iff_tendsto_slope.mp hy) (𝕜:=ℂ)
  refine (h₁.add h₂).congr' ?_
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module,slope_def_module,slope_def_module,
    ← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,inner_sub_left,inner_sub_right,
    hs,hc.self_of_nhds]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

def liftWave (a : RealAxis.HeatSymbol) (t : ℝ) (V : Op) : Op :=
  1 + green a (radiusTime t) * V

variable {V : ℝ → Op}

def ordinaryEq (a : RealAxis.HeatSymbol) (t : ℝ) (V : ℝ → Op) :=
  HasDerivAt V (V t * connector a t * V t) t

theorem ordinaryEq.lift (h : ordinaryEq a t V) :
    HasDerivAt (fun s => liftWave a s (V s))
      (liftWave a t (V t) * connector a t * V t) t := by
  have he : liftWave a t (V t) * connector a t * V t =
      connector a t * V t + green a (radiusTime t) * (V t * connector a t * V t) := by
    simp only [liftWave,add_mul,one_mul,mul_assoc]
  rw [he]
  exact ((deriv_green a t).mul h).const_add _

theorem ordinaryEq.vector (h : ordinaryEq a t V) (i : I) :
    HasDerivAt (fun s => liftWave a s (V s) (e i))
      (liftWave a t (V t) (connector a t (V t (e i)))) t :=
  ((ContinuousLinearMap.apply ℂ H (e i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.lift


end Critical.Tangent.Cubic
