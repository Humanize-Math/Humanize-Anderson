import Critical.AnnulusConstantRare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantCapBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularConstantCapSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantCapBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise





private theorem field_borel (K : Operator) :
    Measurable (fun z : Operator => effectivePotential K (-z)) := by
  classical
  let F (z : Operator) := 1 - (-z)*K
  let S := F ⁻¹' {T | IsUnit T}
  let J (z : Operator) := Ring.inverse (F z) * (-z)
  have hf : Continuous F := by unfold F; fun_prop
  have hs : IsOpen S := (Units.isOpen (R := Operator)).preimage hf
  have hi : ContinuousOn (Ring.inverse : Operator → Operator) {T | IsUnit T} := by
    intro T hT
    obtain ⟨u,rfl⟩ := hT
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hj : ContinuousOn J S :=
    (hi.comp hf.continuousOn (fun _ hz => hz)).mul continuous_id.neg.continuousOn
  have hm := hj.measurable_piecewise (g := fun _ => (0:Operator))
    continuousOn_const hs.measurableSet
  have he : S.piecewise J (fun _ => 0) = J := by
    funext z
    by_cases hz : z ∈ S
    · exact Set.piecewise_eq_of_mem S _ _ hz
    · have h : ¬ IsUnit (F z) := hz
      rw [Set.piecewise_eq_of_not_mem S _ _ hz]
      change 0 = Ring.inverse (F z) * (-z)
      rw [Ring.inverse_non_unit _ h,zero_mul]
  rw [he] at hm
  exact hm

theorem play_potential (j : ℕ) (z : Space Ω) : (h.play j j).V (h.deck j z) = (h.stage j).V z := by
  cases j with
  | zero => rfl
  | succ j =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (j+1) z j (Nat.le_succ j) (fun _ => true)

theorem measured_height (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (ha : A ≤ -w.1) :
    heightAt (s.rolling (-w.1) w.2.1) P j y =
      (h.contact hj hy).S * ∫ z, Alarm.Kernel.constant (h.contact hj hy).field z ∂ν₀ := by
  let K := Alarm.Mass.green h.symbol (radiusTime y)
  let F (x : (Fin (j+2) → FieldSample)) :=
    (⟪e₀,effectivePotential K (-((h.play j j).V x)) e₀⟫_ℂ).re
  have hc : Continuous (fun t : Operator => (⟪e₀,t e₀⟫_ℂ).re) := by fun_prop
  have hm : Measurable F := hc.measurable.comp
    ((field_borel K).comp (h.play_measurable j j).measurable)
  have hu := h.deck_measurable j
  have hv := hu.comp (restore_measurable W)
  have ht := congrArg (fun μ : Measure ((Fin (j+2) → FieldSample)) => ∫ y, F y ∂μ)
    (m.restore_law W φ h.data.i s.grid j)
  change (∫ x, F x ∂(ν₀).map (h.deck j ∘ restore W)) =
    ∫ x, F x ∂(supply P).map (h.deck j) at ht
  rw [integral_map hv.aemeasurable hm.aestronglyMeasurable,
    integral_map hu.aemeasurable hm.aestronglyMeasurable] at ht
  rw [← s.fixed_rolling ha,heightAt]
  have hs : (h.contact hj hy).S = radiusTime y := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  rw [hs]
  refine congrArg (radiusTime y * ·) ?_
  have he (z) : F (h.deck j z) =
      Alarm.Kernel.constant (courseField (s.fixedCourse h.pos w.2.1) j y) z := by
    unfold F
    rw [h.play_potential]
    rfl
  have hf (z) : F (h.deck j (restore W z)) =
      Alarm.Kernel.constant (h.contact hj hy).field z := by
    unfold F
    rw [h.play_potential]
    unfold Alarm.Kernel.constant
    rw [← Contact.arc_field]
    change _ = (⟪e₀,arcPotential h.symbol (h.contact hj hy).b (- -y) z e₀⟫_ℂ).re
    rw [neg_neg]
    rfl
  simp only [Function.comp_apply,hf,he] at ht
  exact ht.symm

end Room
end Gauge
end Critical.Shield.Method.Vary
