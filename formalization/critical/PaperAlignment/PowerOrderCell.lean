import Critical.TangentDuoCell
import Critical.TangentDuoSpinPrice
import PaperAlignment.PowerOrderMoment

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory
variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

theorem Capped.ordered_safe_mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] {S : Set α}
    (h : Capped μ 128 f B) (hs : MeasurableSet S) (he : Bound (μ.restrict S) p f C) (hp : p ≠ 0) :
    ‖∫ z, f z ∂μ‖ ≤ C + Real.sqrt (μ.real Sᶜ)*B := by
  by_cases hi : Integrable f μ
  · have hh := (he.indicator hs).mean hp
    rw [integral_indicator hs] at hh
    rw [←integral_add_compl hs hi]
    exact (norm_add_le _ _).trans (add_le_add hh ((h.bound hi.1).event_mean _))
  rw [integral_undef hi,norm_zero]
  exact add_nonneg he.pos (mul_nonneg (Real.sqrt_nonneg _) h.pos)

end Critical.Tangent.Even


namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orderedDuoCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance orderedDuoCellSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orderedDuoCellBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


local notation "η₁" => (1/100000000 : ℝ)
open Tangent.Match

local notation "cost₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "v₀" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "mark₀" => b.earlierMark k X (v₀) (cost₀)
local notation "μ₀" => Measure.restrict (ν₀) (h.safe (head₁))
attribute [local fun_prop] continuous_physicalHeatVector

variable {dP : ℕ}

/-- The current marked observable is measured at exactly the order used to
bound its local motion. The bounding constant may be chosen separately
at each observation radius. -/
def SignalAt (dP k : ℕ) (X : Column) (r : s.Shot y) (L : ℝ) : Prop :=
  ∀ x : Ends, eLpNorm (fun z => Reading.report (h.contact r.bound r.arc).positive
    (b.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) r z) x)
    (FreeSum.Order.order dP) (μ₀) ≤ ENNReal.ofReal L

theorem ordered_terminal_cell_report (r : s.Shot y)
    (hs : b.EarlierSize k X (v₀) (cost₀) H c)
    (ha : b.SignalAt dP k X r L) (hL : 0 ≤ L) (x : Ends) :
    let a := h.contact r.bound r.arc
    let T := (mark₀) r
    Bound (μ₀) (FreeSum.Order.order dP) (fun z => Reading.report a.positive (T z - ∫ b, T b ∂ν₀) x)
      (2*L + Real.sqrt ((ν₀).real (h.safe (head₁))ᶜ) *
        (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H)))) := by
  intro a T
  have hM := b.earlier_measured k X (v₀) (cost₀) r
  let g (U : Op) := Reading.report a.positive U x
  have hc : Continuous g := by unfold g Reading.report physicalHeatSmoothedKernel; fun_prop
  have he : Bound (μ₀) (FreeSum.Order.order dP) (fun z => g (T z)) L :=
    ⟨hL,hc.comp_aestronglyMeasurable hM,ha x⟩
  have hu : a.S ≤ 1 := h.observation_time r.bound r.arc
  have hc' := Reading.report_bound.choose_spec.1
  have hS := a.positive
  have hβ := q.beta
  have hK := kineticCost_nn s
  let D := Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H))
  have hh : Capped ν₀ 128 (fun z => g (T z)) D := by
    obtain ⟨Y,hY,hy⟩ := hs.total r.bound
    unfold D
    rw [←mul_assoc]
    refine hY.capped.weighted (by positivity) ?_
    filter_upwards [hy] with z hz
    refine (Reading.report_bound.choose_spec.2 hS hu _ x).trans ?_
    have hb := Reading.sandwich_budget a z hu (h.bounded r.bound (restore W z))
      (v₀).2.1 (b.earlierJet k X (v₀) (cost₀) (head₁) z)
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [←mul_assoc, show Reading.report_bound.choose*a.S*(4/β^2/a.S) =
        Reading.report_bound.choose*(4/β^2) by field_simp; ring,
      mul_assoc (Reading.report_bound.choose*(4/β^2)) (kineticCost s + 1) ‖Y z‖]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self (Y z)))
      (by positivity : 0 ≤ kineticCost s+1))
    unfold kineticCost at hK ⊢
    nlinarith only [hK,norm_nonneg (Trajectory.Body.kinetic (v₀).2.1),
      mul_nonneg hK (norm_nonneg (b.earlierJet k X (v₀) (cost₀) (head₁) z))]

  have hm := hh.ordered_safe_mean (h.safe_meas r.bound) he (FreeSum.Order.order_ne dP)
  have hn : ‖g (∫ b, T b ∂ν₀)‖ ≤ L +
      Real.sqrt ((ν₀).real (h.safe (head₁))ᶜ) * D := by
    by_cases hi : Integrable T ν₀
    · change ‖r.cubeEntry h (∫ b, T b ∂ν₀) x‖ ≤ _
      rw [r.cubeEntry_mean h _ hi]
      exact hm
    rw [integral_undef hi]
    simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,norm_zero]
    exact (norm_nonneg _).trans hm
  have hz := (Even.Bound.constant (μ:=ν₀) (p:=(FreeSum.Order.order dP)) hn).mono_measure
    (Measure.restrict_le_self (s:=h.safe (head₁)))
  convert he.sub hz (FreeSum.Order.order_ne dP) using 1
  case h.e'_8 => unfold D; ring
  funext z
  change g (T z - _) = g (T z) - g _
  simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

theorem ordered_terminal_cube
    (hs : b.EarlierSize k X (v₀) (cost₀) H c)
    (ha : b.SignalAt dP k X (s.flat_shot b.grid k) L)
    (hL : 0 ≤ L) (x : UnitTorus) :
    Bound ((ν₀).restrict (h.safe ((level) k))) (FreeSum.Order.order dP) (b.terminalReading k X x)
      ((2*(|D₀*Real.log A|+1))^4*(2*L + Real.sqrt ((ν₀).real (h.safe ((level) k))ᶜ) *
        (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H))))) := by
  let r := s.flat_shot b.grid k
  let T := (mark₀) r
  let ℓ := D₀*Real.log A
  let μ := (ν₀).restrict (h.safe ((level) k))
  let C := 2*L + Real.sqrt ((ν₀).real (h.safe ((level) k))ᶜ) *
    (Reading.report_bound.choose * (4/β^2) * ((kineticCost s + 1)*(3*Real.exp (c*A)*H)))
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let V := ∫ b, T b ∂ν₀
  let E := Shot.cube (b.grid.scale k) ℓ x
  let f (z : Op × Ends) := (r.cubeEntry h (z.1 - V) z.2).re
  let F (z : (ℕ → Ω) × Ends) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f Shot.cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm (ν : Measure Ends) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F (μ.prod ν) := by
    have hh := (b.earlier_measured k X (v₀) (cost₀) r).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    exact hf.comp_aestronglyMeasurable (hh.prodMk measurable_snd.aestronglyMeasurable)
  have h₀ (p : Ends) := b.ordered_terminal_cell_report r hs ha hL p
  have hz := Even.Bound.set_average (ρ:=volume) (FreeSum.Order.order_ne dP) (h₀ (x,x)).pos hm
    (fun p => (h₀ p).major (h₀ p).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) E
  have hp : 0 < b.grid.scale k := Real.exp_pos _
  have hv := hz.scale ((b.grid.scale k ^ 8)⁻¹)
  have he : ‖(b.grid.scale k ^ 8)⁻¹‖ * (volume.real E * C) ≤
      (2*(|D₀*Real.log A|+1))^4*C := by
    rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (h₀ (x,x)).pos
    rw [inv_mul_le_iff₀ (by positivity)]
    exact Shot.cube_volume hp ℓ x
  unfold terminalReading Shot.cellReading
  have hr : r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) = T :=
    funext (b.full_row k X r)
  change Bound μ (FreeSum.Order.order dP) (fun z => r.cubeIntegral h (b.grid.scale k) ℓ
    (r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) z -
      ∫ b', r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) b' ∂ν₀) x) _
  rw [hr]
  simpa only [F,f,V,E,Shot.cubeIntegral,smul_eq_mul] using hv.mono he

theorem ordered_spin_unscaled {G : ℝ} (t : UnitTorus)
    (hu : Even.Bound ((ν₀).restrict (h.safe ((level) i))) (FreeSum.Order.order dP) (b.terminalReading i X t) G) :
    Even.Bound ν₀ (FreeSum.Order.order dP) ((b.terminalWalk X (i+1) i).read t) (G/((Shot.factor A (r₀) w.2.1.2.1 X))) := by
  have ha := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hz := hu.indicator (h.safe_meas (s.flat_shot b.grid i).bound)
  have hm : Measurable ((b.terminalWalk X (i+1) i).read t) :=
    (b.terminalWalk X (i+1) i).measured.comp (measurable_const.prodMk measurable_id)
  refine (hz.weighted (by positivity : 0 ≤ ((Shot.factor A (r₀) w.2.1.2.1 X))⁻¹) hm.aestronglyMeasurable ?_).mono
    (le_of_eq (inv_mul_eq_div _ _))
  filter_upwards [b.terminal_row_formula X (Nat.lt_succ_self i)] with z hq
  rw [hq t,Real.norm_eq_abs]
  by_cases h' : z ∈ b.good
  · rw [indicator_of_mem h',indicator_of_mem (b.safe i h')]
    refine (Shot.trim_self _ _).trans ?_
    rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
  rw [indicator_of_not_mem h',abs_zero]
  positivity
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

