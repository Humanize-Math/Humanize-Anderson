import PaperAlignment.CommonPhiMoveLaw
import PaperAlignment.CommonPhiMovePath
import PaperAlignment.CommonPhiColumnMean
import Critical.AlarmIdentified

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

variable [StandardBorelSpace Ω]
local instance commonPhiMoveMeanL2 : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

include h in
private theorem average_shift (j : ℕ) {R : (ℕ → Ω) → UnitTorusOperator}
    (hi : Integrable R (P₀)) (hr : StronglyMeasurable R) (y : UnitTorus)
    (ht : ∀ u v, move y (m.data W φ h.allowed.data.i a.grid j (restore W u)) =
      m.data W φ h.allowed.data.i a.grid j (restore W v) →
       ∀ f, R v (torusTranslationIsometry y f) = torusTranslationIsometry y (R u f))
    (v : UnitTorusL2) :
    (∫ z, R z ∂(P₀)) (torusTranslationIsometry y v) =
      torusTranslationIsometry y ((∫ z, R z ∂(P₀)) v) := by
  let T := torusTranslationIsometry y
  let X := fun z => T (R z v)
  let Y := fun z => R z (T v)
  have hc (v : UnitTorusL2) : Continuous (fun Q : UnitTorusOperator => Q v) :=
    continuous_id.clm_apply continuous_const
  have hx : Measurable X := ((T.continuous.comp (hc v)).comp_stronglyMeasurable hr).measurable
  have hy : Measurable Y := ((hc (T v)).comp_stronglyMeasurable hr).measurable
  have he := h.moved_law j y hx hy (fun u w hw => (ht u w hw v).symm)
  have hu := congrArg (fun μ : Measure UnitTorusL2 => ∫ x, x ∂μ) he
  dsimp only at hu
  rw [integral_map hx.aemeasurable (show Measurable (fun x : UnitTorusL2 => x) from measurable_id).aestronglyMeasurable,
    integral_map hy.aemeasurable (show Measurable (fun x : UnitTorusL2 => x) from measurable_id).aestronglyMeasurable] at hu
  have hi' : Integrable (fun z => R z v) (P₀) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 v).integrable_comp hi
  rw [ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi]
  exact hu.symm.trans (T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi')

variable (hm : MovingProbes m)
include hm in
theorem mean_shift (y : UnitTorus) (v : UnitTorusL2) :
    let E := h.faceMean hj.le (arcEnd a j)
    E (torusTranslationIsometry y v) = torusTranslationIsometry y (E v) := by
  have he : h.faceMean hj.le (arcEnd a j) = ∫ z, h.inverseAt hj z ∂(P₀) := by
    rw [h.inverseAt_eq]
    rfl
  rw [he]
  refine h.average_shift j (h.inverseAt_integrable hj) (h.inverseAt_strong hj) y ?_ v
  intro u w hw f
  exact h.resolved_shift hj (restore W u) hm hw f

include hm in
theorem second_shift (y : UnitTorus) (v : UnitTorusL2) :
    h.faceSecond hj (torusTranslationIsometry y v) =
      torusTranslationIsometry y (h.faceSecond hj v) := by
  have hs := h.inverseAt_strong hj
  refine h.average_shift j (h.faceSecond_integrable hj) (hs.mul hs) y ?_ v
  intro u w hw f
  have ht (x : UnitTorusL2) :
      h.inverseAt hj w (torusTranslationIsometry y x) =
        torusTranslationIsometry y (h.inverseAt hj u x) :=
    h.resolved_shift hj (restore W u) hm hw x
  simp only [ContinuousLinearMap.mul_apply,ht]

end PhiPlane
end Critical.Shield.Prescribed
