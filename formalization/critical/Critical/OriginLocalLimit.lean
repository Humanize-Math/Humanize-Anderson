import Critical.OriginLocalRate

/-! Local recovery of the insertion velocity on any input supported
in the inner ball. The drive is evaluated only on the patched data. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orLocalLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance orLocalLimitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {v : Input}




namespace Drive
variable (d : Drive s w v)

def derivative (u : ℕ → Tape j) (f : H) :=
  limUnder atTop (fun n => d.change j u n f)

theorem derivative_meas {f : (ℕ → Tape j) → H} (hf : Measurable f) :
    Measurable (fun u => d.derivative u (f u)) := by
  let F (n : ℕ) (u : ℕ → Tape j) := d.change j u n (f u)
  have hc : Continuous (fun p : Op × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm (n) : StronglyMeasurable (F n) :=
    hc.comp_stronglyMeasurable ((d.change_meas j n).prodMk hf.stronglyMeasurable)
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=F) hm).measurable

def localTrace (j : ℕ) (x : UnitTorus) (R : ℝ) :=
  Paths.patch x (12*R) R ∘ d.trace j

theorem localTrace_meas (j : ℕ) (x : UnitTorus) (R : ℝ) :
    Measurable (d.localTrace j x R) :=
  (Paths.patch_meas x (12*R) R).comp (d.trace_meas j)

theorem independent (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (x x' : UnitTorus)
    (hr : 0 < R)
    (hd : 2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ R)
    (he : 32*R ≤ dist x x') :
    IndepFun (d.localTrace j x R) (d.localTrace j x' R) (ν₀) :=
  Paths.patch_independent W φ m s.grid d.index hj x x' (by positivity) hr
    (d.padding hj hy hu) (by linarith only [hr,hd,he])

theorem local_recover (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hA : 1 ≤ (⌊A⌋₊:ℝ)) :
    ∀ᵐ z ∂(ν₀).restrict (d.home.safe j), ∀ (x : UnitTorus) (R : ℝ),
      0 < R → m.cost s.grid ⌊A⌋₊ j ≤ R → ∀ f : H, Inside f x (10*R) →
      d.derivative (d.localTrace j x R z) f = d.home.earlierJet j v z f := by
  filter_upwards [d.limit hw hj] with z hz x R hr hc f hf
  have he (n) : matchOn j (d.trace j z n) (d.localTrace j x R z n) x
      (10*R + m.cost s.grid ⌊A⌋₊ j) := by
    intro l y hy
    exact Alarm.splice_inner hr (d.trace j z n) l y
      (Metric.closedBall_subset_closedBall (by linarith only [hc,hr] :
        10*R + m.cost s.grid ⌊A⌋₊ j ≤ 12*R) hy)
  have h : Continuous (fun L : Op => L f) := continuous_id.clm_apply continuous_const
  have hl : Tendsto (fun n => d.change j (d.localTrace j x R z) n f)
      atTop (𝓝 (d.home.earlierJet j v z f)) :=
    ((h.tendsto _).comp hz).congr (d.change_local hA he hf)
  exact hl.limUnder_eq

end Drive
end Gauge
end Critical.Shield.Method.Vary
