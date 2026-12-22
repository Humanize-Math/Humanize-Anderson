import PaperAlignment.FormArcStage

/-! Physical observation on a closed arc, including the final post-insertion singleton. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOpSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}


namespace ArcRead
variable {x : ℝ} {w : Visit (supply P) (CourseRange W φ m L B)}
open RealAxis.HeatSymbol

variable (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j)
    (y : UnitTorus) (ω : Space Ω) {α : ℝ} (ha : 0 < α)

def medium (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) (ω : Space Ω) : Medium a.a (a.pre j).ref (radiusTime x) (10*q.setup.δ) :=
  ⟨(a.pre j).V ω,(a.pre j).symm ω,step h hj hx ω⟩

theorem physical_potential : courseField a j x ω = (medium h hj hx ω).effective := by
  obtain ⟨G,hG,hk,hs⟩ := h.reference j
  have he : (a.pre j).ref.D = a.a.D := by rw [hk,hs,matrixKinetic_eq_heat]
  exact frozen_arc he (a.pre j) rfl ω (medium h hj hx ω) rfl

def window (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (y : UnitTorus) (ω : Space Ω) : Window :=
  ⟨a.a,(a.pre j).A ω,radiusTime x,Mass.pos _,y,m.probes (Real.exp x),
    m.C*⌊a.i.length⌋₊*Real.exp x,m.width.B*Real.exp x⟩

def resolvent (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (y : UnitTorus) (ω : Space Ω) : RealOp :=
  let v := window a j x y ω
  let R := Readout.resolved (Local.op v.a v.A v.t)
  v.view ∘L ((R.restrictScalars ℝ) ∘L (v.t⁻¹ • v.view.adjoint))

def potential (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (y : UnitTorus) (ω : Space Ω)
    (ha : 0 < α) : RealOp :=
  let v := window a j x y ω
  let S := terminalSmoothing α (radiusTime x) ha.le (Mass.pos _)
  v.view ∘L (v.t • ((S*courseField a j x ω*S).restrictScalars ℝ)) ∘L v.view.adjoint

def response (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (y : UnitTorus) (ω : Space Ω)
    (ha : 0 < α) : EuclideanRealL2 →L[ℝ] UnitTorusL2 :=
  let v := window a j x y ω
  let R := Readout.resolved (Local.op a.a ((a.pre j).A ω) (radiusTime x))
  let S := terminalSmoothing α (radiusTime x) ha.le (Mass.pos _)
  let U := S.restrictScalars ℝ ∘L v.view.adjoint
  U - R.restrictScalars ℝ ∘L (((a.pre j).V ω).restrictScalars ℝ ∘L U)

def marked (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (y : UnitTorus) (ω : Space Ω)
    (ha : 0 < α) : RealOp :=
  (response a j x y ω ha).adjoint ∘L response a j x y ω ha

include h hj hx

theorem resolvent_bound : ‖resolvent a j x y ω‖ ≤ (10*q.setup.δ)⁻¹ := by
  let v := window a j x y ω
  let d : Earlier v (10*q.setup.δ) := Earlier.current (step h hj hx ω)
  have he : resolvent a j x y ω = d.zoom := by
    change v.view ∘L ((Readout.resolved (Local.op a.a ((a.pre j).A ω)
      (radiusTime x))).restrictScalars ℝ ∘L (v.t⁻¹ • v.view.adjoint)) = _
    rw [solve h hj hx ω]
    rfl
  rw [he]
  exact d.zoom_bound (mul_pos (by norm_num) q.setup.pos) le_rfl

theorem potential_bound : ‖potential a j x y ω ha‖ ≤
    (Medium.ceiling α (10*q.setup.δ)+1)*(2*(1+α⁻¹)+1) := by
  let v := window a j x y ω
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hp := Medium.ceiling_nonneg ha hd
  obtain ⟨G,hG,hk,_⟩ := h.reference j
  let b := medium h hj hx ω
  unfold potential
  rw [physical_potential h hj hx ω]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let S := terminalSmoothing α (radiusTime x) ha.le (Mass.pos _)
  let u := v.view.adjoint f
  have hh := b.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (timing hj hx).2.2 u
  change ‖v.view (v.t • S (b.effective (S u)))‖ ≤ _
  refine (@chart_le v.z v.L ⟨v.lpos⟩ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg v.pos.le]
  exact hh.trans (mul_le_mul_of_nonneg_left (v.lift_norm f) (by positivity))

theorem response_bound : ‖response a j x y ω ha‖ ≤ Medium.ceiling α (10*q.setup.δ) := by
  let v := window a j x y ω
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hp := Medium.ceiling_nonneg ha hd
  obtain ⟨G,hG,hk,_⟩ := h.reference j
  unfold response
  rw [solve h hj hx ω]
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro f
  exact ((medium h hj hx ω).test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (timing hj hx).2.2 (v.view.adjoint f)).trans (mul_le_mul_of_nonneg_left (v.lift_norm f) hp)

theorem marked_bound : ‖marked a j x y ω ha‖ ≤ Medium.ceiling α (10*q.setup.δ)^2 := by
  let U := response a j x y ω ha
  refine (U.adjoint.opNorm_comp_le U).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (response_bound h hj hx y ω ha) _

end ArcRead
end Critical.Shield.Alarm.Selection
