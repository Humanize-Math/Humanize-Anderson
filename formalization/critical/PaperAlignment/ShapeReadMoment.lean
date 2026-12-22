import PaperAlignment.ShapeAlarmCubicAngular
import PaperAlignment.ShapeReadVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segAngularSecond : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance segAngularSecondTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

namespace ShapeDrive
variable (d : ShapeDrive F r₀ w v l)


open Alarm.OffBall.Collar Tangent.Origin TwoLoop.Physical
theorem independent (hj : j < F.grid.k) (hy : y ∈ F.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (x x' : UnitTorus)
    (hr : 0 < R)
    (hd : 2*(max (max φ.radius ψ.radius) 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ R)
    (he : 32*R ≤ dist x x') :
    IndepFun (d.localTrace j x R) (d.localTrace j x' R) (ν₀) := by
  have hh := d.independent_three hj hy hu hr (by linarith only [hd,hr]) x x' x' he he
  exact hh.comp measurable_id measurable_fst

theorem price_total (hj : j < F.grid.k)
    (hy : y ∈ F.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost F.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max (max φ.radius ψ.radius) 2 ≤ L) :
    let a := d.home.readTape hj.le hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) unitVector unitVector
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) V z‖^2 ∂ν₀) ≤
      variancePrice σ K C β κ J L ρ τ := by
  intro a V
  have hs := h.frame.lower
  have hσ : Real.sqrt (RealAxis.HeatSymbol.time (-y)) = σ :=
    (congrArg Real.sqrt h.frame.time).trans (Real.sqrt_sq hs.le)
  have hh : 2*(max (max φ.radius ψ.radius) 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ L*σ := by
    rw [hσ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd hs.le
  have hL : 0 < L := by linarith only [h.radius]
  apply h.variance ht
  intro i₁ i₂ i₃ i₄ f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hi hk hl
  have hv := d.independent hj hy hu i₁ i₃ (mul_pos hL hs) hh hl
  let Q := σ^2*magnitude J K β
  exact ⟨_,_,hv.comp (d.sketch_meas a i₁ i₂ (L*σ) Q f₁ f₂)
    (d.sketch_meas a i₃ i₄ (L*σ) Q f₃ f₄),
    d.price_shift hj.le hy hA hE he ht hp hc h h₁ h₂ hi,
    d.price_shift hj.le hy hA hE he ht hp hc h h₃ h₄ hk⟩

theorem price_moment (hj : j < F.grid.k)
    (hy : y ∈ F.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost F.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max (max φ.radius ψ.radius) 2 ≤ L)
    (hM : 0 ≤ M) (hb : variancePrice σ K C β κ J L ρ τ ≤ M^2) :
    let b := d.home.contact hj.le hy
    let V := E.indicator (fun z => variation b (d.excess j z) z unitVector unitVector)
    SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P) V) M := by
  intro b V
  let a := d.home.readTape hj.le hy
  let e := unitVector
  let U := Outer.Residual.entry a (d.primary j) (d.velocity j E) e e
  have heq : U =ᵐ[ν₀] V := d.physical_eq hj.le hy hE he e e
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
  exact (d.price_total hj hy hA hE he ht hp hc h hu hd).trans hb

end ShapeDrive
end ShapeGauges
end Critical.Shield.Method.Vary
