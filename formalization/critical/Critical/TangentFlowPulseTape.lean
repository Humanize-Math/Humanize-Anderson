import Critical.TangentFlowPulseCone
import Critical.AnnulusBallExterior

/-! A completed tape defined using only noise coordinates supported inside the given ball. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

private theorem completion (j : ℕ) (x : UnitTorus) {r : ℝ} (hr : 0 < r) :
    ∃ G : (Fin (j+2) → RegionalNoiseSample (testing (2*r) x)) → Tape j,
      Measurable G ∧ completeAt j x r = G ∘ parts (testing (2*r) x) := by
  let E := testing (2*r) x
  have he : IsCompact E := Metric.isClosed_closedBall.isCompact
  letI := isCompact_iff_compactSpace.mp he
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  let f := parts (d := j+2) E
  have hf : Measurable f := parts_measurable E
  apply Measurable.exists_eq_measurable_comp
  intro S hs
  let X := completeAt j x r ⁻¹' S
  have hx : MeasurableSet X := completeAt_measurable j x r hs
  have hd : Disjoint (f '' X) (f '' Xᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨u,hu,rfl⟩ ⟨v,hv,hev⟩
    exact hv (show completeAt j x r v ∈ S from (completeAt_local j x hr v u hev).symm ▸
      (show completeAt j x r u ∈ S from hu))
  obtain ⟨T,ht,hc,hm⟩ :=
    (hx.analyticSet_image hf).measurablySeparable (hx.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm ?_ (fun u hu => ht (Set.mem_image_of_mem f hu))⟩
  intro u hu
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp hc
    (Set.mem_image_of_mem f (show u ∈ Xᶜ from hn)) hu

theorem raw_completed (h : s.Room w) {j : ℕ} (hj : j < s.grid.k) (x : UnitTorus)
    {r R : ℝ} (hr : 0 < r) (hu : 2*r+m.padding φ h.data.i s.grid j ≤ R) :
    ∃ G : (ℕ → Ω) → Tape j, Measurable[(rawInfo W (testing R x)).space] G ∧
      ∀ᵐ z ∂ν₀, matchOn j (m.restoredTape W φ h.data.i s.grid j z) (G z) x r := by
  let E := testing (2*r) x
  have he : IsCompact E := Metric.isClosed_closedBall.isCompact
  have hh (v) (hv : v ∈ E) : Metric.closedBall v (m.padding φ h.data.i s.grid j) ⊆
      testing R x := by
    intro u hu'
    have h₁ := Metric.mem_closedBall.mp hv
    have h₂ := Metric.mem_closedBall.mp hu'
    exact Metric.mem_closedBall.mpr (by linarith only [h₁,h₂,hu,dist_triangle u v x])
  obtain ⟨p,hp,heq⟩ := raw_part W φ h.data.i m s.grid hj he hh
  obtain ⟨g,hg,hg'⟩ := completion j x hr
  let V := testing R x
  have hm : Measurable[(rawInfo W V).space] (rawRead W V) := Measurable.of_comap_le le_rfl
  refine ⟨g ∘ p ∘ rawRead W V,hg.comp (hp.comp hm),?_⟩
  filter_upwards [heq] with z hz
  let v := m.restoredTape W φ h.data.i s.grid j z
  have hv : (g ∘ p ∘ rawRead W V) z = completeAt j x r v :=
    (congrArg g hz).trans (congrFun hg' v).symm
  rw [hv]
  intro k a ha
  exact congrArg (fun f : RegionalNoiseSample (testing r x) => f ⟨a,ha⟩)
    (congrFun (completeAt_inside j x hr v).symm k)

end Room
end Gauge
end Critical.Shield.Method.Vary

