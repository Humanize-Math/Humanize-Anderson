import Critical.AnnulusRawGrid
import Critical.AnnulusProjectScan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatCubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}



/-- The two torus variables are in physical units. The first is in a unit
cell after rescaling, and the second is within the prescribed separation. -/
def cube (r ℓ : ℝ) (u : UnitTorus) : Set (UnitTorus × UnitTorus) :=
  {v | dist v.1 u < r/2 ∧ dist v.1 v.2 ≤ ℓ*r}

def cubeEntry (T : UnitTorusOperator) (v : UnitTorus × UnitTorus) :=
  (((a₀).S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (warm_pos (a₀).positive) T v

theorem cubeEntry_mean (H : (ℕ → Ω) → UnitTorusOperator) (hi : Integrable H ν₀)
    (v : UnitTorus × UnitTorus) :
    p.cubeEntry h (∫ z, H z ∂ν₀) v = ∫ z, p.cubeEntry h (H z) v ∂ν₀ := by
  let L : UnitTorusOperator →L[ℂ] ℂ :=
    { toFun := fun T => p.cubeEntry h T v
      map_add' := by
        intro T U
        simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
          inner_add_right,mul_add]
      map_smul' := by
        intro c T
        simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,
          inner_smul_right,RingHom.id_apply,smul_eq_mul]
        ring
      cont := by unfold cubeEntry physicalHeatSmoothedKernel; fun_prop }
  exact (L.integral_comp_comm hi).symm

def cubeIntegral (r ℓ : ℝ) (T : UnitTorusOperator) (u : UnitTorus) :=
  (r^8)⁻¹ * ∫ v in cube r ℓ u, (p.cubeEntry h T v).re

theorem cubeIntegral_measured {H : (ℕ → Ω) → UnitTorusOperator} (hm : StronglyMeasurable H)
    (r ℓ : ℝ) :
    Measurable (fun x : UnitTorus × (ℕ → Ω) => p.cubeIntegral h r ℓ (H x.2) x.1) := by
  let F (v : UnitTorus × UnitTorus) (z : ℕ → Ω) := (p.cubeEntry h (H z) v).re
  have hf : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (warm_pos (a₀).positive) (H z)))
    · intro v
      have hc : Continuous (fun T => (p.cubeEntry h T v).re) := by
        unfold cubeEntry physicalHeatSmoothedKernel; fun_prop
      exact (hc.comp_stronglyMeasurable hm).measurable
  let G (x : UnitTorus × (ℕ → Ω)) (v : UnitTorus × UnitTorus) :=
    (cube r ℓ x.1).indicator (fun t => F t x.2) v
  have hg : Measurable (Function.uncurry G) := by
    let E := {v : (UnitTorus × (ℕ → Ω)) × (UnitTorus × UnitTorus) | v.2 ∈ cube r ℓ v.1.1}
    have he : MeasurableSet E := by
      exact (measurableSet_lt (measurable_snd.fst.dist measurable_fst.fst)
        (measurable_const (a:=r/2))).inter
        (measurableSet_le (measurable_snd.fst.dist measurable_snd.snd)
          (measurable_const (a:=ℓ*r)))
    exact (hf.comp (measurable_snd.prodMk measurable_fst.snd)).indicator he
  have hi : StronglyMeasurable (fun x => ∫ y, G x y) := hg.stronglyMeasurable.integral_prod_right'
  have he (u) : MeasurableSet (cube r ℓ u) :=
    (measurableSet_lt (measurable_fst.dist (measurable_const (a:=u))) (measurable_const (a:=r/2))).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) (measurable_const (a:=ℓ*r)))
  simp only [cubeIntegral,← MeasureTheory.integral_indicator (he _)]
  exact measurable_const.mul hi.measurable

end Gauge.Shot
end Critical.Shield.Method.Vary
