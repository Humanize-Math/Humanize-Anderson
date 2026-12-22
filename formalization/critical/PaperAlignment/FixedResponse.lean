import PaperAlignment.FixedMotion
import PaperAlignment.FixedUniform
import Critical.TransitArcVisitLocal

/-! Pair the derivative with the same physical terminal operator
after adjusting both incident vectors, at all allowed references. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


open Tangent Lens Lens.Annular

theorem ref_add (v : Input) (U : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :
    p.testActual h hx₀ v k z + p.atFunctional h hx₀ k z (U z) =
      p.testDifferential h hx₀ v (p.shiftedJet h v U) k z := by
  let f : UnitTorusL2 := p.testVector h hx₀ k z
  have he : p.atFunctional h hx₀ k z (U z) =
      (-(refSum t₀ (kinetic x₀) k)^2) * (⟪U z f,f⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
    rfl
  rw [he,testActual,testDifferential,testDifferential,shiftedJet,ContinuousLinearMap.add_apply,
    ← add_assoc,inner_add_left,inner_add_left,Complex.add_re,Complex.add_re]
  unfold f
  simp only [inner_add_left,Complex.add_re]
  ring

theorem ref_response (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :
    let f := Pin.heat (c₀) (p.refInput h hx₀ z k)
    p.testDifferential h hx₀ v D k z =
      ((refSum t₀ (kinetic x₀) k)^2*(c₀).base^2) * (⟪p.terminal h v D z f,f⟫_ℂ).re := by
  intro f
  have hg : (c₀).G z f = (p.testVector h hx₀ k z : UnitTorusL2) := by
    unfold f
    rw [p.refInput_heat]
    exact DFunLike.congr_fun (p.read_relation h hx₀ z).hit (torusOperatorMode 1 k)
  have he : lift (c₀) z f = p.testVector h hx₀ k z := Subtype.ext hg
  rw [testDifferential,terminal,sandwich_pairing,he,hg,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (c₀).base_pos).ne',mul_neg,← neg_mul]

include hx₀ in
theorem ref_symbol {y : ℝ} (ht : radiusTime y ≤ 1) (hk : lowProbe k) :
    |refSum (radiusTime y) (kinetic x₀) k| ≤ 195/(radiusTime y) := by
  have hx := hx₀.1
  have he := Mass.pos y
  have hv : (radiusTime y) * refSymbol (kinetic x₀) k ≤ 194 := by
    refine (mul_le_of_le_one_left (refSymbol_pos hx k).le ht).trans ?_
    have h₁ : refSymbol (kinetic x₀) k ≤ 3/2*massiveFrequency 1 k :=
      (cube (0,0,kinetic x₀) hx).upper k
    have hx' : massiveFrequency 1 k ≤ 129 := visit_frequency hk
    linarith only [h₁,hx']
  have hq : refShift (radiusTime y) (kinetic x₀) k ≤ 1/(radiusTime y) :=
    (correctionSymbol_le_inv_time he (refSymbol_pos hx k)).trans_eq (one_div _).symm
  rw [abs_of_pos (refSum_pos he hx k),refSum,le_div_iff₀ he]
  linarith only [hv,(le_div_iff₀ he).mp hq]


end Shot
end Gauge
end Critical.Shield.Method.Vary
