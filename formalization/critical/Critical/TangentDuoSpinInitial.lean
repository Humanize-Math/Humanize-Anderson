import Critical.TangentDuoTurnFirst
import Critical.TangentDuoSpinAlarms
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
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
local instance duoSpinInitialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinInitialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


def SpinInitial (i : ℕ) (X : Column) (H L : ℝ) : Prop :=
  let a := b.front i
  let v := forward (r₀) w.2.1.2.1 X
  (∀ z, ‖a.b.V z‖ ≤ L/a.S) ∧
  ‖kinetic v.2.1‖ ≤ L*H ∧
  Capped ((ν₀).restrict (h.safe ((level) i))) 256
    (b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i)) (L*H/a.S)

theorem spin_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), m.Localized ρ 1 K)
    (o : ℕ) {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1/50000) :
    ∃ D : ℕ, 1 ≤ D ∧
    ∀ᶠ A in atTop, ∀ {D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
    {h : s.Room w} (b : FlatBoard h θ D₀), A ≤ -w.1 → |D₀| ≤ A →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : Column} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H →
      shortSize s (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) ≤ A^9*H →
      ∀ j < b.grid.part.count,
        (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
        (b.grid.scale j)^2 ≤ A^(o-1)*s.startTime → 1 ≤ o →
        b.SpinInitial j X H (A^D) := by
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let a₀ := o*r+5+9
  let b₀ := o*t+1
  let d₀ := (b₀+38+o+1)*n+a₀
  refine ⟨1+o+d₀,by omega,?_⟩
  filter_upwards [terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,Room.width_variable W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1), eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    Even.choose_order, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4*basisCharge))]
      with A hm hw hpu hR hφ hψ hθ' h₂ h₃ h₄ hord h₆
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro D₀ s w h b hP h₁ hs hgu X H hh hv hX j hj hc hV₀ ho
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^9*H) := by
    refine (mul_le_mul h₆ hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  let l := s.grid.firstFace (b.grid.atTime j)
  obtain ⟨l₀,hl,hlend,hface,_⟩ := b.turn_last_face hj hu hθ'
  have hV : s.grid.t (l₀+1) ≤ A^o*s.grid.t 0 :=
    (hface.trans (mul_le_mul_of_nonneg_left hV₀ hA.le)).trans_eq (by
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel ho,s.grid.start])
  have hT := b.panel_begin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := b.panel_earlier hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A) := by
    have hz := b.terminal_levels (hi.trans hj.le)
    change s.grid.firstFace (b.grid.atTime i) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at hz
    rwa [b.grid.last] at hz
  have he' : l < s.grid.k := (hf j le_rfl).1
  have hcut : s.grid.t (l+1) ≤ A^o*s.grid.t 0 := (hf j le_rfl).2.1
  have width := hw (by omega : 0 < 2*p) hpa h b.room hL
  have hq := b.panel_linear_walk (j:=j) hP hφ hψ hθ' (fun i hi => hc i (Nat.le_of_lt_succ hi))
    (fun u hu => hpu h hP hu _) (fun i hi => hs _ (he i hi)) hgu (hm s)
    ((by decide : 128 ≤ 256).trans hn') width hX hY
    (fun i hi => hr (hf i hi).1 (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
    (fun i hi => ht (hf i hi).1 (hf i hi).2.1 hR)
    (Nat.le_succ j) he'.le (ht he' hcut hR)
  have hu := linear_growth s (row_growth s b.grid.fit.positive.le le_rfl h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s D₀ A p o b₀)^(j+1)*A^a₀ ≤ A^d₀ := by
    unfold d₀
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s D₀ A p o b₀)) (by unfold n;omega : j+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s D₀ A p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^9*H) ≤ A^d₀*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+9 from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=j+1) (le_add_of_nonneg_right (linearTransfer_nn s D₀ A p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  have hb₀ : Even.Capped ν₀ 256
      (b.terminalValue j X (b.terminalWalk X j) l) (A^d₀*H/s.startTime) := by
    obtain ⟨Y,hY',hY''⟩ := hq
    refine Even.Capped.mono ⟨Y,hY'.limit hn',hY''⟩ ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  have hW := b.panel_tangent he'.le hgu (hm s) (width.limit hn') _ hX hY (hr he' hcut)
  have hS : (b.front j).S ≤ A^o*s.startTime := (hf j le_rfl).2.2
  have hk₀ : ‖kinetic (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^d₀*H := by
    refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [s.large]))).trans hx))
    have hτ := s.startTime_pos
    exact le_add_of_nonneg_left (by positivity)
  have hA₁ : 1 ≤ A := by linarith only [s.large]
  have hA₂ : 2 ≤ A := by linarith only [s.large]
  have hfront := (b.front j).positive
  refine ⟨?_,?_,?_⟩
  · intro z
    refine (h.bounded (s.flat_shot b.grid j).bound (restore W z)).trans ?_
    rw [div_le_div_iff₀ s.startTime_pos hfront]
    refine (mul_le_mul h₄ hS hfront.le hA.le).trans ?_
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₁ (by omega)) s.startTime_pos.le
  · exact hk₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₁ (by omega)) hh)
  have hc' := (hW.1.mono (div_le_div_of_nonneg_right hx s.startTime_pos.le)).sub
    (hb₀.mono_measure Measure.restrict_le_self) (by decide)
  have heq : b.earlierJet j X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)
      (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) l =
      (fun z => h.tangentJet l z (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)) -
      b.terminalValue j X (b.terminalWalk X j) l := by
    funext z
    have hs₀ (α : ℝ) (T : Op) : (α:ℂ) • T = α • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    unfold earlierJet Room.correctedJet
    rw [hs₀]
    rfl
  change Capped _ 256 (b.earlierJet j X _ _ l) _
  rw [heq]
  refine hc'.mono ?_
  rw [←add_div,div_le_div_iff₀ s.startTime_pos hfront,←two_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hA₂ (by positivity)) hS hfront.le (by positivity)).trans_eq ?_
  rw [pow_add A (1+o),pow_add A 1 o,pow_one]
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
