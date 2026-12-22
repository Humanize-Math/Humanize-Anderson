import PaperAlignment.FieldComplete
import PaperAlignment.SpeedNear
import PaperAlignment.SpeedCoefficient

/-! Compact choice for an arbitrary finite family of real observations.
The compact set need not consist of points on previously selected paths. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionSelectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (DirectionTest)

namespace FieldSpeed
variable {θ g d : ℝ} {v y : State} {D₀ : DirectionTest}


open Trajectory (StripPoint Sensors LocalRay NearLip physicalSpeed toPaper fromPaper)
variable {ι : Type} {F : ι → StripPoint → ℝ} {D₁ : Set StripPoint} {V : ℝ}

theorem wider_ray {f : StripPoint → ℝ} (h : LocalRay f w (direction v) V)
    (hv : 0 < V) : ∀ᶠ u in 𝓝 w, LocalRay f u (direction v) (2*V) := by
  obtain ⟨S,hS,he⟩ := h (2*V) (by linarith)
  filter_upwards [interior_mem_nhds.mpr hS] with z hz
  intro r hr
  refine ⟨S,mem_interior_iff_mem_nhds.mp hz,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  exact fun u hu => (ht u hu).trans (mul_le_mul_of_nonneg_right hr.le (le_of_lt ht'))

def family (F : ι → StripPoint → ℝ) (N C θ V : ℝ) : Sensors State where
  ι := ι
  X := fun _ => ℝ
  metric := fun _ => inferInstance
  read := F
  use := fun _ => Set.univ
  rate := fun _ => 2*V
  allowed := fun w => {v | Bounds N C w.2.1.2.1 (Gauge.leading w.2.1)
    (Tangent.Radii.radius N N θ 0) v}
  convex := fun _ _ hu _ hv _ _ ha hb he => blend hu hv ha hb he

theorem local_bounds (hg : 0 < w.2.1.2.1) (hn : 0 < N) (hl : 0 < Gauge.leading w.2.1)
    (hq : |2*w.2.1.2.1*v.2.1 - Gauge.leading w.2.1*(w.2.1.2.1^2)^2| ≤
      Tangent.cost C*(w.2.1.2.1^2)^2*N^(-1/200:ℝ))
    (hk : ‖kinetic v‖ ≤ 184*(1+C)*w.2.1.2.1^2*N^(-1/200:ℝ))
    (hm : |v.1| * Tangent.Radii.radius N N θ 0 ^ 2 ≤ 2*N) :
    ∀ᶠ p in 𝓝 w, Bounds N C p.2.1.2.1 (Gauge.leading p.2.1)
      (Tangent.Radii.radius N N θ 0) v := by
  let c (p : Input) := p.2.1.2.1
  have hc : ContinuousAt c w := by unfold c; fun_prop
  have hz : 0 < c w := hg
  have h₁ : ∀ᶠ p in 𝓝 w,
      |2*c p*v.2.1 - Gauge.leading p.2.1*(c p^2)^2| <
        (Tangent.cost C+1)*(c p^2)^2*N^(-1/200:ℝ) := by
    refine ContinuousAt.eventually_lt ?_ ?_ ?_
    · exact ((((continuousAt_const.mul hc).mul continuousAt_const).sub
        ((leading_cont hl).mul ((hc.pow 2).pow 2))).abs)
    · fun_prop
    exact hq.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (lt_add_one _) (by positivity)) (by positivity))
  have h₂ : ∀ᶠ p in 𝓝 w, ‖kinetic v‖ < (184*(1+C)+1)*c p^2*N^(-1/200:ℝ) := by
    refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
    exact hk.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (lt_add_one _) (by positivity)) (by positivity))
  filter_upwards [h₁,h₂] with u hu hv
  exact ⟨hu.le,hv.le,hm⟩

def DirectionAt (F : ι → StripPoint → ℝ) (N C θ V : ℝ) (w : StripPoint) : Prop :=
  let g := w.2.1.2.1
  0 < g ∧ 0 < Gauge.leading w.2.1 ∧ g^2*N ≤ 64 ∧
  ∃ v : State, |2*g*v.2.1 - Gauge.leading w.2.1*(g^2)^2| ≤
    Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) ∧
    ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) ∧
    |v.1| * Tangent.Radii.radius N N θ 0 ^ 2 ≤ 2*N ∧
    ∀ i, NearLip (F i) w ∧ LocalRay (F i) w (direction v) V

def kineticLimit (N C : ℝ) := 184*(1+C)*(64/N)*N^(-1/200:ℝ)

theorem family_choice [Finite ι] (hN : 0 < N) (hC : 0 ≤ C) (hV : 0 < V)
    (hp : ∀ w ∈ D₁, DirectionAt F N C θ V w) :
    (family F N C θ V).LocalChoice D₁ (velocities kinetic (kineticLimit N C)) := by
  intro w hw
  obtain ⟨hg,hl,hg',v,hq,hk,hm,ht⟩ := hp w hw
  refine ⟨v,hk.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hN).mpr hg') (by positivity)) (by positivity)
  have he := eventually_all.mpr (fun i => wider_ray (ht i).2 hV)
  exact ((local_bounds hg hN hl hq hk hm).and he).filter_mono nhdsWithin_le_nhds |>.mono
    fun _ hu => ⟨hu.1,fun i _ => hu.2 i⟩

end FieldSpeed
end Critical.Shield.Method.Vary
