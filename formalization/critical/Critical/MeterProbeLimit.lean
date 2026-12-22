import Critical.MeterModeGraph
import Critical.MeterPlane
import Critical.ClockDiagonalPair

/-! Continuity of the centered zero mode and of the normalizing
factor for the moving kinetic symbol. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseWeightsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
open LinearFlow.Meter Tangent
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)
local notation "j₀" => g.grid.firstFace y
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)



include h in
theorem probe_value (z : ℕ → Ω) :
    p.observedMode 0 w z =
      ((⟪e₀,(p.baseVector z 0 w:UnitTorusL2)⟫_ℂ).re - refValue y) / (refValue y)^2 := by
  have he : (c₀).planeBase 0 = refValue y := by
    rw [Contact.planeBase,p.mode_symbol h]
    rw [show matrixSymbol (G w.2.1) 0 = 1 by
      simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]]
    rfl
  have hh := (c₀).plane_identity 0 z
  rw [he] at hh
  rw [p.mode_eq 0 h,p.baseVector_eq z 0 h]
  exact ((div_eq_iff (sq_pos_of_pos (ref_pos y)).ne').mpr (hh.trans (mul_comm _ _))).symm

theorem probe_limit {a : ℕ → Input} (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (ht : Tendsto a atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀, Tendsto (fun n => p.observedMode 0 (a n) z) atTop
      (𝓝 (p.observedMode 0 w z)) := by
  filter_upwards [continuous_seq p.bound hw ht] with z hz
  have hv := (p.vector_continuity z 0 hw ht hz 0).1
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(e₀))).inner (𝕜 := ℂ) hv)
  rw [p.probe_value hw.self_of_nhds]
  refine ((hh.sub_const (refValue y)).div_const _).congr' ?_
  filter_upwards [ht.eventually hw] with n hn
  exact (p.probe_value hn z).symm

theorem centered_limit {a : ℕ → Input} (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (ht : Tendsto a atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀, Tendsto (fun n => p.centeredProbe (a n) z) atTop
      (𝓝 (p.centeredProbe w z)) := by
  obtain ⟨C,_,hb⟩ := p.uniform_mode
  have h := p.probe_limit hw ht
  have he : Tendsto (fun n => ∫ z, p.observedMode 0 (a n) z ∂ν₀) atTop
      (𝓝 (∫ z, p.observedMode 0 w z ∂ν₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (p.mode_meas _ _).aestronglyMeasurable) (integrable_const _) ?_ h
    intro n
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _ _ _
  exact h.mono fun z hz => hz.sub he

include h in
theorem ref_continuous (k : Grid 4) (y : ℝ) :
    ContinuousAt (fun u : Input => refSum (radiusTime y) (kinetic u.2.1) k) w := by
  have hh : ContinuousAt (fun u : Input => refSymbol (kinetic u.2.1) k) w := by
    unfold refSymbol matrixSymbol matrixForm
    simp only [G,Matrix.of_apply]
    fun_prop
  have ht := (corrSlope_deriv (f:=fun a : ℝ => a) (s:=refSymbol (kinetic w.2.1) k) (Mass.pos y) (refSymbol_pos (room_small h).le k)
    (hasDerivAt_id' _)).continuousAt
  exact hh.add (ht.tendsto.comp hh.tendsto)

end Shot
end Gauge
end Critical.Shield.Method.Vary
