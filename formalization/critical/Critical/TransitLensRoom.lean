import Critical.TransitLensTape
import Critical.TransitSeedMotion
import Critical.MeterSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge.Room
variable {w : Input} (h : s.Room w)
open RealAxis.HeatSymbol

private theorem lens_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
    (h : Screen.Lower a (Screen.form A) (time s) δ) (hd : β ≤ δ)
    (v : UnitTorusDomain) :
    β*‖(v:UnitTorusL2)‖^2 ≤
      time s * (⟪a.screened s A v,(v:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a (time s) = a.L s := by
    rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := h v
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl

def full_view (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) : Contact (Space Ω) β where
  s := -y
  b := h.stage j
  a := Readout.reference h.data
  principal := (h.kinetic_stage j).trans (matrixKinetic_eq_heat h.cube)
  pos := q.beta
  gap z := lens_gap (h.lower hj z _ (s.grid.onArc hj hy).before
    (s.grid.onArc hj hy).after) s.step


theorem read (hj : s.grid.firstFace (-Critical.Budget.a*Z) ≤ s.grid.k)
    (hy : -Critical.Budget.a*Z ∈ s.grid.arc (s.grid.firstFace (-Critical.Budget.a*Z)))
    {f : Fourier → ℝ} (hf : Controlled Z f) :
    s.test Z f w = ∫ z,
      f (realPart (kernel16 ((h.contact hj hy).d.atDamping (Lens.dampRate Z) z)))
      ∂(Seed.product P : Measure (ℕ → Ω)) := by
  let j := s.grid.firstFace (-Critical.Budget.a*Z)
  let d := h.full_view hj hy
  let F : Operator → ℝ := fun R => f (realPart (kernel16 R))
  have hm : Measurable F := hf.continuous.measurable.comp
    (realPart_lipschitz.continuous.measurable.comp kernel16_continuous.measurable)
  have he : d.s = Critical.Budget.a*Z := by
    change -(-Critical.Budget.a*Z) = _
    ring
  have hp : 0 < Lens.dampRate Z := Real.exp_pos _
  let hn := s.rolling_good.2.1.1
  let b := m.startAt h.data.i s.grid B h.data.c h.data.kinetic (Readout.reference h.data) hn j j
  have hg (x) : b.A (m.data W φ h.data.i s.grid j x) = d.b.A x :=
    m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic
      (Readout.reference h.data) hn j j le_rfl x
  have ha := Lens.tape (m.data_measurable W φ h.data.i s.grid j)
    (restore_measurable W) (m.restore_law W φ h.data.i s.grid j) d b hg F hm hp
  rw [Gauge.test,dif_pos h.pos]
  change (∫ x, F (Seed.View.observed (d.b.A x) d.a Z) ∂supply P) = _
  simp only [Lens.observe d he]
  rw [← ha]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg F (Lens.restrictDamp (restore_measurable W) d (h.contact hj hy)
    rfl rfl rfl hp z).symm

end Gauge.Room
end Critical.Shield.Method.Vary
