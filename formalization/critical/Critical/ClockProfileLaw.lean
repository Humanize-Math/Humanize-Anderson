import Critical.ClockProfileFace

/-! Identity in law for every Fourier diagonal on the initial physical arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}

namespace Projected
variable (p : s.Projected x K N δ)


theorem ufield (hx : Trajectory.Body.Safe β J L x) :
    courseField (s.sample x) (p.data.index 0) p.beginTime =
      p.retained.field (p.data.index 0) p.beginTime := by
  have ho : p.visit.p.Origin W φ (2+1) B := by rw [p.source]; exact (s.valid hx).origin
  rw [← p.source]
  exact retained_field ho p.retained (p.data.prior 0) (p.chosen 0)

theorem first_charge (hx : Trajectory.Body.Safe β J L x) :
    p.firstCharge = ProbabilityTheory.variance
      (Alarm.Kernel.constant (s.firstOperator hx p.face).field) π₀ := by
  have hw := (m.scalar_cost W φ q (record s.pos x) (s.mesh x) (s.start x)
    (s.fits_at x) (Trajectory.Body.principal s.pos x hx s.large) s.step
    ((s.mesh x).onArc p.face.bound p.face.inside) (s.sample x).x).1
  simp only [Mesh.onArc,neg_neg] at hw
  change _ = ProbabilityTheory.variance
    (Alarm.Kernel.constant (courseField (s.sample x) (p.data.index 0) p.beginTime))
    (supply P) at hw
  rw [p.ufield hx] at hw
  exact hw.symm

open scoped ComplexConjugate

theorem first_mean (hx : Trajectory.Body.Safe β J L x) (k : Grid 4) :
    TwoLoop.Physical.M p.retained (p.data.index 0) k p.beginTime =
      (∫ z, probeValue (s.firstOperator hx p.face).field k z ∂π₀).re := by
  let e := torusOperatorMode 1 k
  let b := s.firstOperator hx p.face
  let H := fun A : UnitTorusOperator => (⟪e,A e⟫_ℂ).re
  have hh (z : ℕ → Ω) : probeValue b.field k z = (H (b.field z) : ℂ) := by
    have hc : conj ⟪e,b.field z e⟫_ℂ = ⟪e,b.field z e⟫_ℂ := by
      rw [inner_conj_symm,b.field_symmetric]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact show (⟪e,b.field z e⟫_ℂ).im = 0 by linarith
  have hw := (m.field_ident W φ q (record s.pos x) (s.mesh x) (s.start x)
    (s.fits_at x) (Trajectory.Body.principal s.pos x hx s.large) s.step
    ((s.mesh x).onArc p.face.bound p.face.inside) (s.sample x).x H
    (by intro I _ U hm; exact Complex.continuous_re.measurable.comp
          ((innerSL ℂ e).measurable.comp (hm e)))).integral_eq
  simp only [Mesh.onArc,neg_neg] at hw
  change (∫ z, H (b.field z) ∂π₀) =
    ∫ z, H (courseField (s.sample x) (p.data.index 0) p.beginTime z) ∂supply P at hw
  rw [p.ufield hx] at hw
  change _ = (∫ z, probeValue b.field k z ∂π₀).re
  simp_rw [hh]
  rw [integral_complex_ofReal,Complex.ofReal_re,hw]
  rfl

theorem first_matrix (hx : Trajectory.Body.Safe β J L x) :
    TwoLoop.Physical.matrix (fun k => TwoLoop.Physical.M p.retained (p.data.index 0) k p.beginTime) =
      measuredMatrix (Seed.product P) (probeValue (s.firstOperator hx p.face).field) := by
  simp_rw [p.first_mean hx]
  rfl
theorem first_reading (h : p.Ready) (hx : Trajectory.Body.Safe β J L x) :
    (p.run h).value 0 = Real.sqrt
      (Trajectory.Body.G x+measuredMatrix (Seed.product P)
        (probeValue (s.firstOperator hx p.face).field)).det/(d₀*p.firstCharge) := by
  rw [← p.first_matrix hx,run,p.data.measured h 0 (Or.inl rfl),
    show (8:ℝ)*(1/(16*Real.pi^2))=d₀ by unfold d₀; ring]
  rfl

theorem final_reading (h : p.Ready) :
    (p.run h).value (p.run h).n = p.finalValue := by
  change (p.data.run h).value p.data.n = _
  rw [p.data.measured h p.data.n (Or.inr le_rfl),
    show (8:ℝ)*(1/(16*Real.pi^2))=d₀ by unfold d₀; ring]
  rfl

end Projected
end Gauge
end Critical.Shield.Method.Vary
