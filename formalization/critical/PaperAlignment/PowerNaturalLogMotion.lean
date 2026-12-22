import PaperAlignment.PowerNaturalPrimitive
import PaperAlignment.PowerNaturalCell
import PaperAlignment.PowerOneMotion
import PaperAlignment.PowerNaturalLogPrice
import Critical.TangentDuoSpinCosts
import Critical.TangentDuoSpinBeams
import Critical.TangentDuoSpinPrice

/-! A physical motion observed in a ball at any fixed center, before and after averaging. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance naturalPowerLogTurnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1950000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance naturalPowerLogTurnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance naturalPowerLogTurnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

variable {dP : ℕ}

theorem naturalPower_spin_extreme (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {π : ℝ} (hb : Even.Bound ν₀ (FreeSum.NaturalOrder.order dP) ((b.terminalWalk X (i+1) i).read (FreeSum.tile t k)) (π/Shot.factor A (r₀) w.2.1.2.1 X)) :
    FreeSum.NaturalOrder.Bill dP ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t k z) (π+π) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  let v := FlatTape.sampleRows b.grid (b.terminalWalk X (i+1))
  have he := v.conditional_even W (h.channels (last)) S (b.spinTag hi k) t
    (FreeSum.NaturalOrder.order_ne dP) hb
  have hm : Measurable (b.spinValue hi X t k) :=
    ((a.realize W S).tested (b.spinTag hi k)).comp (measurable_const.prodMk measurable_id)
  have hh : FreeSum.NaturalOrder.Bill dP ν₀ (b.spinValue hi X t k) (π/Shot.factor A (r₀) w.2.1.2.1 X + π/Shot.factor A (r₀) w.2.1.2.1 X) :=
    ⟨he.pos,hm,he.upper⟩
  have hc : 0 < Shot.factor A (r₀) w.2.1.2.1 X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (hh.scale (Shot.factor A (r₀) w.2.1.2.1 X)).mono ?_
  rw [abs_of_pos hc,← add_div,mul_div_cancel₀ _ hc.ne']

theorem naturalPower_spin_primitive (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {π : ℝ} (hy : FreeSum.NaturalOrder.Bill dP ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t k z) π) :
    FreeSum.NaturalOrder.Bill dP ν₀ (fun z => ‖Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t k z‖) (Turn.stop*π) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  let u : FreeSum.Step (L₁) := fun _ => (false,⟨0,b.ready.annulus⟩)
  let p := b.spinEdge hi k u
  have hp : p ∈ S.active := by
    change p ∈ ((pairs₀) (i+1)).active
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨⟨i,hi⟩,k,u⟩,Finset.mem_univ _,rfl⟩,Nat.lt_succ_self _⟩
  exact a.naturalPower_primitive_bound W S p hp t (c:=Shot.factor A (r₀) w.2.1.2.1 X) (B:=π) hy


/-- Keep the exponential error from discarding the exceptional samples. -/
theorem naturalPower_step_reading (i : ℕ) (hn : 64 ≤ A)
    (hD : 0 ≤ L) (hsig : b.NatSignalAt dP i X (s.flat_shot b.grid i) L)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (x : UnitTorus) :
    Even.Bound ((ν₀).restrict (h.safe ((level) i))) (FreeSum.NaturalOrder.order dP) (b.terminalReading i X x)
      (cellPrice A D₀ * (2*L + Real.exp (-A) * (Real.exp (-A)*H))) := by
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [hn]
  refine (b.naturalPower_terminal_cube hs hsig hD x).mono ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have he : Real.sqrt ((ν₀).real (h.safe ((level) i))ᶜ) ≤
      Real.exp (-(2*historyExponent m + 80)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans ?_⟩
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,mul_le_mul_of_nonneg_right (crudePrice_history m) hp.le,
      mul_nonneg (historyExponent_nonneg m) hp.le]
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  have hkr := kineticCost_nn s
  have hR := Reading.report_bound.choose_spec.1
  refine (mul_le_mul he (mul_le_mul hr (mul_le_mul hk
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) hH)
      (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  simp only [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hH


theorem naturalPower_envelope (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)] (hn : 64 ≤ A)
    (hD : 0 ≤ L) (hsig : b.NatSignalAt dP i X (s.flat_shot b.grid i) L)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hacc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hl : 1 ≤ Real.log A) (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hg : 0 < g) (hd : g/4 ≤ |b.spinDen i|) (t : UnitTorus)
    (I : Finset (FreeSum.Cell (b.grid.cells ⟨i,hi⟩)))
    (hI : (I.card:ℝ) ≤ colours (FreeSum.depth A (c₁))^2) :
    FreeSum.NaturalOrder.Bill dP (ν₀) (localEnvelope (b.ready.cells ⟨i,hi⟩)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) * b.spinValue hi X t i z) (b.spinNoise hi t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hi X t i z) I (b.spinDen i))
      (naturalPowerLog dP A D₀*((A^θ)⁻¹*((L + Real.exp (-A) * (Real.exp (-A)*H)/2))/g)) := by
  have ha := s.pos
  have hp : (0:ℝ) < (b.grid.cells ⟨i,hi⟩) := by exact_mod_cast NeZero.pos _
  have hR : 0 ≤ (L + Real.exp (-A) * (Real.exp (-A)*H)/2) := by positivity
  have hP : 0 ≤ cellPrice A D₀ := by unfold cellPrice; positivity
  have hs₀ (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) : FreeSum.NaturalOrder.Bill dP ν₀
      (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
      (4*cellPrice A D₀ * (L + Real.exp (-A) * (Real.exp (-A)*H)/2)) := by
    refine (b.naturalPower_spin_extreme hi X t j (b.naturalPower_spin_unscaled _
      (b.naturalPower_step_reading i hn hD hsig hs hH hacc hr hu _))).mono ?_
    exact le_of_eq (by ring)
  have hsys : 16*(D₀*Real.log A)/((b.grid.cells ⟨i,hi⟩):ℝ) ≤ ((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hlog := hl
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self D₀)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg D₀) (zero_le_one.trans hlog),hlog]
  refine Response.naturalPower_envelope_price (r:=(OffBall.regions W).completed) (x:=t)
    (b.ready.cells ⟨i,hi⟩) hc hR ?_ hd hI hg ?_ ?_ (fun j => b.naturalPower_spin_primitive hi X t j (hs₀ j)) ?_
  · intro j k
    exact hc.separation.trans
      (move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k (tile t j))
  · refine ⟨by positivity,⟨fun j => (hs₀ j).meas, b.spin_zero hi X t, ?_, ?_⟩,
      fun j => measurable_const.mul (b.spin_window hi X t j hsys)⟩
    · exact fun j => ⟨(hs₀ j).meas.aestronglyMeasurable,
        (hs₀ j).bound.trans_lt ENNReal.ofReal_lt_top⟩
    intro j
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs₀ j).bound).trans_eq
      (ENNReal.toReal_ofReal (hs₀ j).nn)
  · refine FreeSum.NaturalOrder.scalar_row W (last) t ?_ le_rfl
    rw [← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith only [hl,abs_nonneg D₀]
  intro j _
  have hw := b.beams_radius hi hl
  exact ((b.spin_inside hi X t j (hw.trans
    (by linarith only [hc.width] : (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)))/16 ≤
      ((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))))).const_smul
        (Shot.factor A (r₀) w.2.1.2.1 X)).norm.measurable

theorem naturalPower_step_ball (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)] (hn : 64 ≤ A)
    (hD : 0 ≤ L) (hsig : b.NatSignalAt dP i X (s.flat_shot b.grid i) L)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hacc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hl : 1 ≤ Real.log A) (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hg : 0 < g) (hd : g/4 ≤ |b.spinDen i|) (t x : UnitTorus) :
    Even.Bound (ν₀) (FreeSum.NaturalOrder.order dP) (fun z => beams ((last)+1) x (b.grid.scale i) (b.turnStep i X t z))
      (naturalPowerLog dP A D₀*((A^θ)⁻¹*((L + Real.exp (-A) * (Real.exp (-A)*H)/2))/g)) := by
  let n := b.grid.cells ⟨i,hi⟩
  let R := (c₁)*Real.log A/(n:ℝ)
  let I := footprint n R x t
  have hnn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hW : R ≤ (FreeSum.depth A (c₁):ℝ)/n :=
    (show R ≤ 2*R by linarith only [show 0 < R from hc.width]).trans hc.distance
  have hc' := b.naturalPower_envelope hi hn hD hsig hs hH hacc hr hu hl hc hg hd t I (footprint_card hW)
  have ht : b.grid.scale i ≤ R/4 := by
    unfold R
    rw [div_right_comm,le_div_iff₀ hnn,mul_comm]
    linarith only [(b.turn_spacing hi).2,hl,mul_nonneg (abs_nonneg D₀) (zero_le_one.trans hl)]
  have he (k : FreeSum.Cell n) : ‖b.spinBasis hi t k‖ ≤ 1 :=
    (test_one (last) (FreeSum.tile t k) (inv_pos.mpr hnn)).le
  refine ⟨hc'.nn,?_,?_⟩
  · have hm := (b.turnStep_strong i X).comp_measurable
      (show Measurable (fun z : ℕ → Ω => (t,z)) from measurable_const.prodMk measurable_id)
    exact ((beams ((last)+1) x (b.grid.scale i)).continuous.comp_stronglyMeasurable hm).aestronglyMeasurable
  refine (eLpNorm_mono_ae ?_).trans hc'.bound
  filter_upwards [b.spinTotal_step hi X t,b.beams_primitive hi X t hl] with z hstep hp
  rw [hstep,Real.norm_eq_abs]
  exact (whirl_footprint (b.ready.cells ⟨i,hi⟩)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
    (b.spinNoise hi t) (b.spinBasis hi t)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z)
    (b.spinDen i) z x hc.width.le ht he (b.beams_basis hi t hl) hp).trans (le_abs_self _)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


