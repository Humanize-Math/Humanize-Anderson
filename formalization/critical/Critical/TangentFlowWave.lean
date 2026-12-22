import Critical.TangentFlowForms


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWaveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

/-! Fourier coordinates before and after the infinitesimal perturbation.
The tested row contains the sign of the physical change. -/
def entry (V : Op) (i j : I) := ⟪e i,V (e j)⟫_ℂ

def marked (a : RealAxis.HeatSymbol) (t : ℝ) (V : Op) (D : I → H) (i j : I) :=
  ⟪liftWave a t V (e i),D j⟫_ℂ

variable {V : ℝ → Op} {D : ℝ → I → H}

theorem ordinaryEq.trace (h : ordinaryEq a t V) (i j : I) :
    Trace a t (fun s => entry (V s) i j) (fun l => entry (V t) i l * entry (V t) l j) := by
  let T := ((innerSL ℂ (e i)).comp (ContinuousLinearMap.apply ℂ H (e j))).restrictScalars ℝ
  unfold ordinaryEq at h
  have he := T.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s => entry (V s) i j) (entry (V t * connector a t * V t) i j) t at he
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv]
  simp only [entry,ContinuousLinearMap.mul_apply]
  exact right_series (V t) (e i) (V t (e j))

structure MassEq (a : RealAxis.HeatSymbol) (t : ℝ) (V : ℝ → Op)
    (D : ℝ → I → H) (D' : I → H) : Prop where
  ordinary : ordinaryEq a t V
  symmetric : ∀ u v, ⟪V t u,v⟫_ℂ = ⟪u,V t v⟫_ℂ
  continuous : ∀ j, ContinuousAt (fun s => D s j) t
  across : ∀ i j, ∀ᶠ s in 𝓝 t, ⟪liftWave a t (V t) (e i),D s j⟫_ℂ =
    ⟪D' i,liftWave a s (V s) (e j)⟫_ℂ

theorem MassEq.trace {D' : I → H} (h : MassEq a t V D D') (i j : I) :
    Trace a t (fun s => marked a s (V s) (D s) i j) (fun l =>
      marked a t (V t) (D t) i l*entry (V t) l j +
        entry (V t) i l*marked a t (V t) (D t) l j) := by
  have he := form_deriv (u:=fun _ => D' i) (h.ordinary.vector i)
    (h.ordinary.vector j) (h.continuous j) (h.across i j)
  refine ⟨he.differentiableAt,?_⟩
  unfold marked
  rw [he.deriv]
  refine ((left_series (a:=a) (t:=t) (liftWave a t (V t)) (D t j) (V t (e i))).add
    (right_series (liftWave a t (V t)) (D' i) (V t (e j)))).congr_fun ?_
  intro l
  rw [entry,entry,h.symmetric,(h.across i l).self_of_nhds,mul_add,add_comm]


end Critical.Tangent.Cubic
