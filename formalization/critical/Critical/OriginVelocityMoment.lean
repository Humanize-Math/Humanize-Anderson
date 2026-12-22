import Critical.OriginVelocityBudget
import Critical.OriginVelocityScalar
import Critical.OriginReadPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovMomentTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ} {r : Rules}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Drive
variable (d : Drive s w v)


theorem price_moment (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max φ.radius 2 ≤ L)
    (hM : 0 ≤ M) (hb : variancePrice σ K C β κ J L ρ τ ≤ M^2) :
    let b := d.home.contact hj.le hy
    let V := E.indicator (fun z => variation b (d.home.earlierJet j v z) z unitVector unitVector)
    SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P) V) M := by
  intro b V
  let a := d.home.readTape hj.le hy
  let e := unitVector
  let U := Outer.Residual.entry a (d.primary j) (d.velocity j E) e e
  have heq : U =ᵐ[ν₀] V := d.physical_eq hw hj.le hy hE he e e
  have hs := h.frame.lower
  have hK := h.frame.cost
  have hJ := h.cost
  have hd' := q.beta
  let D := (1+K/β)*‖e‖
  have hd₀ : 0 ≤ D := by unfold D;positivity
  have hv (z : Tape j) : ‖state a z e‖ ≤ D := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((a.G z).le_of_opNorm_le
      (a.solve z).choose_spec.2 _)).trans ?_)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((a.b.V z).le_opNorm _)
      (div_nonneg a.positive.le hd'.le))).trans ?_
    have he' : a.S * ‖a.b.V z‖ ≤ K := h.frame.bound z
    unfold D
    rw [add_mul,one_mul]
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he' hd'.le) (norm_nonneg _))
  have he₀ : ∀ᵐ z ∂ν₀, ‖U z‖ ≤ D*(J/σ^2*D) := by
    filter_upwards [h.bound] with z hz
    have hc' : ‖d.velocity j E z‖ ≤ J/σ^2 := (le_div_iff₀' (by positivity)).mpr hz
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hv _) (((d.velocity j E z).le_opNorm _).trans
      (mul_le_mul hc' (hv _) (norm_nonneg _) (by positivity))) (norm_nonneg _) hd₀)
  have hr := RMS.exception (P:=Seed.product P) (X:=U) (h.meas _ _) (le_refl 0)
    (by positivity : 0 ≤ D*(J/σ^2*D)) MeasurableSet.univ zero_le_one
    (by simp) he₀ (.of_forall fun _ hz => absurd (Set.mem_univ _) hz)
  have hh : (fun z => ‖Trajectory.centeredRead (Seed.product P) U z‖^2) =ᵐ[ν₀]
      (fun z => ‖Trajectory.centeredRead (Seed.product P) V z‖^2) := by
    filter_upwards [heq] with z hz
    rw [Trajectory.centeredRead,Trajectory.centeredRead,hz,integral_congr_ae heq]
  refine ⟨hM,hr.center.energy.int.congr hh,?_⟩
  rw [← integral_congr_ae hh]
  exact (d.price_total hw hj hy hA hE he ht hp hc h hu hd).trans hb

end Drive
end Gauge
end Critical.Shield.Method.Vary

