import Critical.AnnulusFreeTerminalLate
import Critical.AnnulusFreeTerminalEarly
import Critical.AnnulusFreeRareApart
import Critical.TangentDuoTurnChain


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalMiddleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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
local instance freeTerminalMiddleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalMiddleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


local notation "rad" => b.grid.scale
local notation "Z₀" => ℕ → Ω

/-- Only one endpoint is used to locate the exceptional set. -/
theorem spin_off_exception {k : ℕ} (hi : i < endIndex)
    (he : b.SpinAllExcursions hi X H k) (p : Atom)
    (_hm : MeasurableSet (b.spinQuiet k i p.1))
    (hbad : 2*(ν₀).real (h.safe ((level) i) \ b.spinQuiet k i p.1) ≤ Real.exp (-(β*A/4))) :
    Capped ((ν₀).restrict (h.safe ((level) i) \ b.spinQuiet k i p.1))
      128 (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (A^(-15:ℝ)*H) := by
  letI := b.turn_pos hi
  let u : FreeSum.Cell (b.grid.cells ⟨i,hi⟩) := 0
  let t := p.1 - unitScreeningGridCentre _ u
  have ht : tile t u = p.1 := by unfold tile t; exact sub_add_cancel _ _
  let S := h.safe ((level) i)
  let E := S \ b.spinQuiet k i p.1
  refine he t u ((ν₀).restrict E) (Measure.restrict_mono Set.diff_subset le_rfl) ?_ ?_ p
  · rw [Measure.real_def,Measure.restrict_apply_univ]
    exact (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hbad
  intro D hD
  left
  rw [ht,Measure.real_def,Measure.restrict_apply hD]
  exact le_rfl

/-- The probability exponent uses the terminal cutoff β. -/
theorem spin_restore_price (q : Plan β) :
    ∀ᶠ A : ℝ in atTop, ∀ {H : ℝ}, 0 ≤ H →
      2*Real.exp (-(63/(128*80)*(20*β*A)))*H ≤ A^(-80:ℝ)*H := by
  let δ := 63/(128*80)*(20*β)
  have hδ : 0 < δ := by have := q.beta; unfold δ; positivity
  filter_upwards [relay_decay hδ 0 zero_le_two,eventually_ge_atTop (1:ℝ)] with A hc ha H hh
  have he := (hc (A:=A) le_rfl (by linarith only [ha]) hh le_rfl).2
  rw [show 63/(128*80)*(20*β*A)=δ*A by unfold δ; ring]
  simpa only [mul_zero,pow_zero,mul_one] using he

theorem spin_middle_clock {D : ℕ} (hp : b.SpinPast i X H j D) :
    s.grid.t ((level) i) ≤ A^36*s.grid.t ((level) j) := by
  have ha := s.pos
  have h₀ := (s.grid.onArc (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc).before
  have h₁ := (s.grid.onArc (s.flat_shot b.grid j).bound (s.flat_shot b.grid j).arc).after
  change s.grid.t ((level) i) ≤ RealAxis.HeatSymbol.time (-(b.grid.atTime i)) at h₀
  change RealAxis.HeatSymbol.time (-(b.grid.atTime j)) ≤ _ at h₁
  rw [RealAxis.HeatSymbol.time,neg_neg] at h₀ h₁
  have h₂ : (rad j)^2 ≤ 2*s.grid.t ((level) j) := h₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)
  refine h₀.trans ((pow_le_pow_left₀ (Real.exp_pos _).le hp.2.2.1 2).trans ?_)
  rw [mul_pow,←pow_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
  have h₃ : 2 ≤ A^2 := (show 2 ≤ A by linarith only [s.large]).trans
    (le_self_pow₀ (by linarith only [s.large]) (by decide))
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (pow_add A (17*2) 2).symm

def SpinMiddle (hi : i < endIndex) (X : Column) (H : ℝ) : Prop :=
  let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  ∀ p : Atom, (ℓ₀)*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r →
    let S := h.safe ((level) i)
    let F := fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p
    Capped ((ν₀).restrict S) 128 F (2*(A^(-15:ℝ)*H)) ∧
    Capped ((ν₀).restrict S) 2 F (A^(-80:ℝ)*H)

theorem spin_middle (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a : PulseLensCharges q) (e : PulseInitial q)
    (c : ℝ) (o D : ℕ) (hM : 0 < D₀)
    (hwidth : 12000*((D+171:ℕ):ℝ)/a.κ ≤ D₀)
    (he : relayThreshold e.γ (o+1) ≤ D₀/2) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} (hi : i < b.grid.part.count)
      {X : Column} {H : ℝ},
      0 < H → 1 ≤ θ*Real.log A →
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      h.Activation (s.grid.firstFace (b.grid.atTime i)) (Real.exp (-β*A)) →
      b.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)
        (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) H c →
      (b.SpinInitial i X H (A^o) ∨ ∃ j, b.SpinPast i X H j D ∧
        b.SpinAllExcursions hi X H (s.grid.firstFace (b.grid.atTime j))) →
      b.SpinMiddle hi X H := by
  have hlog := Real.tendsto_log_atTop.const_mul_atTop (half_pos hM)
  have he₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) β q.beta).eventually
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [spin_axis_price a c D hwidth,spin_axis_test q Ω a c D₀,
    spin_restore_price q,Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 18,
    relay_discount e.pos (o+1) he,Board.switch_ready W φ m B,
    hlog.eventually (eventually_ge_atTop (20000000:ℝ)),hlog.eventually (eventually_ge_atTop e.C),
    eventually_ge_atTop e.C,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (1/β),
    eventually_ge_atTop (2*Real.pi/β),he₀] with
    A hprice htest hfast hfault hdiscount hready hM₁ hM₂ hC ha hβ hπ hsmall
    s w h θ b i hi X H hH hl hs hact hv hbranch p hp hup S F
  let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hA := s.pos
  have h₀ := one_le_two.trans ha
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hr : r ≤ b.grid.scale i := (div_le_iff₀' hn).mpr (b.turn_spacing hi).1
  have hr' : b.grid.scale i ≤ 2*r := by
    unfold r
    rw [←mul_div_assoc,mul_one]
    exact (le_div_iff₀' hn).mpr (b.turn_spacing hi).2
  obtain ⟨hend,ht⟩ := b.front_end hi hl
  have hp₀ : Alarm.Thermal.Slender (b.grid.atTime i) :=
    plate_slender q.beta hA hπ hend.le
  let R := D₀*Real.log A*b.grid.scale i
  have hsp : 0 < b.grid.scale i := Real.exp_pos _
  have hR : R/2 < dist p.1 p.2 := by
    unfold R
    linarith only [hp,mul_le_mul_of_nonneg_left hr' (mul_nonneg hM.le (Real.log_nonneg h₀))]
  have hf : dist p.1 p.2 ≤ A^2*b.grid.scale i := hup.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg A))
  have hs₀ : MeasurableSet S := h.safe_meas ht.le
  rcases hbranch with ho|⟨j,hpast,hexc⟩
  · have hh : D₀/2*Real.log A*b.grid.scale i < dist p.1 p.2 := by
      unfold R at hR; linarith only [hR]
    have hu : A^2*b.grid.scale i ≤ 1 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hsmall
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hend.le) (sq_nonneg A)).trans hsmall
    have hu' := b.spin_axis_dawn e (M:=D₀/2) (o:=o+1) (by omega) hH ht ho hC hp₀ p hh hM₂ hM₁
      (hh.le.trans (hf.trans hu))
    have hcut := (hdiscount le_rfl (by linarith only [ha]) hH.le (b.front i).positive).1
    have hc := hu'.mono (show _ ≤ A^(-80:ℝ)*H by
      exact (le_mul_of_one_le_left hu'.pos one_le_two).trans hcut)
    refine ⟨hc.mono ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h₀
        (by norm_num : (-80:ℝ) ≤ -15)) hH.le).trans (le_mul_of_one_le_left
          (by positivity) one_le_two)
    obtain ⟨Z,hZ,hz⟩ := hc
    refine ⟨S.indicator Z,((hZ.indicator hs₀).limit (by decide)).mono_measure
      Measure.restrict_le_self,?_⟩
    filter_upwards [hz,ae_restrict_mem hs₀] with z hz' hz''
    rwa [Set.indicator_of_mem hz'']
  have hrj : 0 < b.grid.scale j := Real.exp_pos _
  have hbound : 4*(b.front j).S ≤ (b.front i).S := by
    rw [b.front_radius,b.front_radius,show (4:ℝ) = 2^2 by norm_num,←mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
      (ha.trans (le_self_pow₀ h₀ (by decide))) hrj.le).trans hpast.2.1) 2
  have hratio : (b.grid.scale i)^2/(b.front j).S ≤ A^34 := by
    rw [div_le_iff₀ (b.front j).positive,b.front_radius]
    have he := pow_le_pow_left₀ hsp.le hpast.2.2.1 2
    rw [mul_pow,←pow_mul] at he
    exact he
  have htime := b.spin_middle_clock hpast
  have hh : 2*(ν₀).real (S \ b.spinQuiet (s.grid.firstFace (b.grid.atTime j)) i p.1)
      ≤ Real.exp (-(β*A/4)) := by
    obtain ⟨E,_,he,hf'⟩ := hfault h ht (s.flat_shot b.grid i).arc hact htime p.1
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) zero_le_two) he
    exact fun z hz => Classical.byContradiction fun hn => hz.2 ⟨hz.1,hf' z hn⟩
  have hm : MeasurableSet (b.spinQuiet (s.grid.firstFace (b.grid.atTime j)) i p.1) :=
    hs₀.inter (rest_event _ _ _ _ _)
  have hbad := b.spin_off_exception hi hexc p hm hh
  have hβ' : 1/β ≤ Real.exp A := hβ.trans (by linarith only [Real.add_one_le_exp A])
  have hr₀ := hready s
  have hlim : 1 ≤ D₀*Real.log A := by linarith only [hM₁]
  have hR₀ : b.grid.scale i ≤ R := le_mul_of_one_le_left hsp.le hlim
  have hR₁ : R ≤ D₀*A*b.grid.scale i := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos hA]) hM.le) hsp.le
  have htest' := htest b hr₀ (s.flat_shot b.grid j) hv hH
    (le_mul_of_one_le_left hH.le (one_le_pow₀ h₀ (n:=D))) hpast.2.2.2
    (b.grid.interval j).2 hpast.2.1 hR₀ hR₁
  have hx : dist p.1 p.2 ≤ A^3*b.grid.scale i/2 := by
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg A)) hsp.le
    linarith only [hf,hl]
  have hquiet := b.spin_axis_transfer hd hs hv hH hr₀ hβ' (b.terminal_levels hpast.1) ht p hx
    (show R/240 ≤ dist p.1 p.2 by linarith only [hR₀,hR,hsp]) a hp₀ hbound htest'
  have hu₀ : (b.front j).S⁻¹ ≤ Real.exp A^6 := by
    let u := s.flat_shot b.grid j
    rw [b.front_radius]
    exact (hr₀.2.2 h u.bound u.arc).start
  have hts : (b.front j).S ≤ (b.grid.scale i)^2 := by
    have he : (b.front i).S = (b.grid.scale i)^2 := b.front_radius i
    rw [←he]
    linarith only [hbound,(b.front j).positive]
  have hgood := hquiet.mono (hprice hH.le (b.front j).positive hsp hts hp₀.1 hu₀ hratio)
  refine Board.active_price (A:=20*β*A) hs₀ hm ha hH.le ?_ (hfast hH.le) hgood hbad
  rw [show -(20*β*A)/80=-(β*A/4) by ring]
  exact hh

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
