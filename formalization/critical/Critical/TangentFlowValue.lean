import Critical.TangentFlowHermitian
import Critical.ContactScalarVariance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalValueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalValueTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room

theorem records_height (h : s.Room w) (hA : A ≤ -w.1) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) :
    radiusTime y * ‖Cubic.avg ν₀ (h.records σ X j y 0 0).value‖ =
      |heightAt (s.rolling (-w.1) w.2.1) P j y| := by
  let c := h.contact hj hy
  let u := h.readTape hj hy
  let T := m.data W φ h.data.i s.grid j
  let f : H := e 0
  let F (z : Shield.Method.Tape j) := (⟪f,u.field z f⟫_ℂ).re
  have hm : Measurable F := Complex.continuous_re.measurable.comp
    ((continuous_const.inner continuous_id : Continuous (fun x : H => ⟪f,x⟫_ℂ)).measurable.comp (u.field_meas f))
  have hi := m.data_measurable W φ h.data.i s.grid j
  have hv := hi.comp (restore_measurable W)
  have he := congrArg (fun μ : Measure (Shield.Method.Tape j) => ∫ z, F z ∂μ) (m.restore_law W φ h.data.i s.grid j)
  dsimp only at he
  rw [integral_map hv.aemeasurable hm.aestronglyMeasurable,
    integral_map hi.aemeasurable hm.aestronglyMeasurable] at he
  have hf (z : Space Ω) : u.field (T z) = courseField (s.fixedCourse h.pos w.2.1) j y z := by
    have hh (l) : (h.play l l).V (h.deck l z) = (h.stage l).V z := by
      cases l with
      | zero => rfl
      | succ k =>
        exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
          s.rolling_good.2.1.1 (k+1) z k (Nat.le_succ k) (fun _ => true)
    have ht : u.b.V (T z) = (h.stage j).V z := hh j
    rw [← u.arc_field,show -u.s = y from neg_neg _,arcPotential,ht]
    rfl
  have he' : (h.records σ X j y 0 0).value =
      (fun z => (F (T (restore W z)):ℂ)) := by
    funext z
    have hc : conj ⟪f,u.field (T (restore W z)) f⟫_ℂ =
        ⟪f,u.field (T (restore W z)) f⟫_ℂ := by rw [inner_conj_symm,u.field_symmetric]
    have hr := congrArg Complex.im hc
    rw [Complex.conj_im] at hr
    change ⟪f,arcPotential c.a c.b y z f⟫_ℂ = _
    have hx := c.arc_field z
    rw [show -c.s = y from neg_neg _] at hx
    rw [hx]
    refine (h.read_exact hj hy f f z).trans ?_
    change ⟪f,u.field (T (restore W z)) f⟫_ℂ = _
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  rw [he',Cubic.avg,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
  change (∫ x, F (T (restore W x)) ∂ν₀) = (∫ x, F (T x) ∂supply P) at he
  rw [he,← s.fixed_rolling hA,heightAt,abs_mul,abs_of_pos (Alarm.Mass.pos _)]
  congr 2
  exact integral_congr_ae (.of_forall fun z => by
    change (⟪f,u.field (T z) f⟫_ℂ).re = _
    rw [hf]
    rfl)

end Room
end Gauge
end Critical.Shield.Method.Vary
