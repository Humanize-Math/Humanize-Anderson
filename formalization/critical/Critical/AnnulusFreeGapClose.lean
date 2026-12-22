import Critical.AnnulusFreeGapStripe
import Critical.TangentDuoSpinLoss
import Critical.TangentDuoPanelPair
import Critical.SpatialRestartOrbitTerminalPressure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapCloseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapCloseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapCloseVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "R₀" => 2*A^11*rad
local notation "γ₀" => 2*historyExponent m+60

private theorem gap_restrict_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℂ} {r : ℝ} (hs : MeasurableSet S)
    (hy : Capped (μ.restrict S) 128 Y r) : Capped (μ.restrict S) 2 Y r := by
  obtain ⟨f,hf,hu⟩ := hy
  refine ⟨_,((hf.indicator hs).limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self,?_⟩
  filter_upwards [hu,ae_restrict_mem hs] with z hz hS
  rw [Set.indicator_of_mem hS]
  exact hz

private theorem gap_restrict_twice {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (α × α)} {S : Set α} {Y : α → ℂ} {r : ℝ} (hs : MeasurableSet S)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    (hy : Capped (μ.restrict S) 2 Y r) :
    Capped (ν.restrict (S ×ˢ S)) 2 (fun z => Y z.1 - Y z.2) (2*r) := by
  obtain ⟨f,hf,hu⟩ := hy
  have he := (ae_restrict_iff' hs).mp hu
  have hf' := hf.indicator hs
  rw [two_mul]
  refine ⟨_,((hf'.lift _ h₁).add (hf'.lift _ h₂) (by decide)).mono_measure Measure.restrict_le_self,?_⟩
  apply (ae_restrict_iff' (hs.prod hs)).mpr
  filter_upwards [h₁.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he] with z hz hz' hS
  rw [Set.indicator_of_mem hS.1,Set.indicator_of_mem hS.2]
  exact (norm_sub_le _ _).trans (add_le_add (hz hS.1) (hz' hS.2))

theorem gap_close (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A)
    (hd : DecisionJets W φ m B) (hw : A ≤ -w.1)
    (hA : 20000000 ≤ A) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hφ : 2*φ.radius ≤ A^(θ/2)) (hm : m.d.φ.radius ≤ A^(θ/2)) (ha : m.dependency ≤ A)
    (hV : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H
      (γ₀)) (hH : 0 < H) {γ : ℝ}
    (hh : SlotSize (b.front i) (A^3*rad) (Real.exp A^21) γ)
    (hdec : 2*(4096*(Real.exp A^21)^11*Real.sqrt γ)*
      Real.exp ((2*historyExponent m + 61 + 3)*A) ≤ Real.exp (-40*A))
    (x : UnitTorus) (p : Atom) (hx : dist p.2 x ≤ (R₀)/10) :
    let S := h.safe ((level) i)
    Capped ((twins W (testing (R₀) x)).restrict (S ×ˢ S)) 128
      (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
        Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) (Real.exp (-40*A)*H) := by
  intro S
  let u := s.flat_shot b.grid i
  let v := forward (r₀) w.2.1.2.1 X
  have hk := (b.front_end hi hl).2
  have h₀ : 1 ≤ A := by linarith
  have hr : 0 < rad := Real.exp_pos _
  have h₁ : 80*A^(θ/2)*rad ≤ R₀ := by
    have hu : A^(θ/2) ≤ A^10 := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num;linarith)
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    rw [show (11:ℕ) = 1+10 by decide,pow_add,pow_one,←mul_assoc]
    exact mul_le_mul (by linarith) hu (Real.rpow_nonneg s.pos.le _) (by linarith)
  have h₂ : 20000000*(A^3*rad) ≤ R₀ := by
    have hu := pow_le_pow_right₀ h₀ (by decide : (3:ℕ) ≤ 10)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    rw [show (11:ℕ) = 1+10 by decide,pow_add,pow_one,←mul_assoc]
    exact mul_le_mul (by linarith) hu (pow_nonneg s.pos.le 3) (by linarith)
  have hc := b.terminal_double hd u le_rfl hk u.arc hw le_rfl hθ hφ hm ha h₁ h₂ hV hH x p hx hh
  refine hc.mono ?_
  have hK : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp ((γ₀)*A)*H :=
    le_trans ((norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))) hV.1
  have hp := s.pos
  have hL : 0 ≤ (γ₀) := by linarith only [historyExponent_nonneg m]
  have hU : H ≤ Real.exp ((γ₀)*A)*H :=
    le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (mul_nonneg hL hp.le))
  have hs₀ : 3 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
  have hs := mul_le_mul_of_nonneg_right hs₀ (by positivity : 0 ≤ Real.exp ((γ₀)*A)*H)
  rw [←mul_assoc (Real.exp (4*A)),←Real.exp_add,
    show 4*A + (γ₀)*A = (2*historyExponent m + 61 + 3)*A by ring] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hdec hH.le)
  linarith only [mul_le_mul_of_nonneg_left (show H + ‖Trajectory.Body.kinetic v.2.1‖ +
      4*(Real.exp ((γ₀)*A)*H) ≤ 2*(Real.exp ((2*historyExponent m + 61 + 3)*A)*H) by
        linarith only [hs,hK,hU]) (show 0 ≤ 4096*(Real.exp A^21)^11*Real.sqrt γ by positivity)]


private theorem gap_twice_by {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (α × α)} [IsProbabilityMeasure ν] {S : Set α} (hs : MeasurableSet S)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    (hp : 0 < A) (hb : 1 ≤ A) (hH : 0 < H) (Y : α → ℂ) {a d R r : ℝ} (ha : 10*A^2 ≤ A^11)
    (hr : 0 < R) (hr' : r ≤ R) (ht : d ≤ a + r/2)
    (hc : d ≤ 2*A^11*R/10 → Capped (ν.restrict (S ×ˢ S)) 128
      (fun z => Y z.1 - Y z.2) (Real.exp (-40*A)*H))
    (hf : A^2*r < a → Capped (μ.restrict S) 2 Y (Real.exp (-31*A)*H)) :
    Capped (ν.restrict (S ×ˢ S)) 2 (fun z => Y z.1 - Y z.2) (2*(Real.exp (-31*A)*H)) := by
  by_cases hx : d ≤ 2*A^11*R/10
  · refine (gap_restrict_limit (hs.prod hs) (hc hx)).mono ?_
    have he : Real.exp (-40*A) ≤ Real.exp (-31*A) := Real.exp_le_exp.mpr (by linarith only [hp])
    exact (mul_le_mul_of_nonneg_right he hH.le).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply gap_restrict_twice hs h₁ h₂ (Y:=Y)
  apply hf
  have h₄ := mul_le_mul_of_nonneg_left hr' (sq_nonneg A)
  have h₅ := mul_le_mul_of_nonneg_right (show 1 ≤ A^2 from one_le_pow₀ hb) hr.le
  linarith only [hx,ht,hr',h₄,h₅,mul_le_mul_of_nonneg_right ha hr.le,hr]

theorem gap_twice (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A)
    (hd : DecisionJets W φ m B) (hw : A ≤ -w.1)
    (hA : 20000000 ≤ A) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hφ : 2*φ.radius ≤ A^(θ/2)) (hm : m.d.φ.radius ≤ A^(θ/2)) (ha : m.dependency ≤ A)
    (hV : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H
      (γ₀)) (hH : 0 < H) {γ : ℝ}
    (hh : SlotSize (b.front i) (A^3*rad) (Real.exp A^21) γ)
    (hdec : 2*(4096*(Real.exp A^21)^11*Real.sqrt γ)*
      Real.exp ((2*historyExponent m + 61 + 3)*A) ≤ Real.exp (-40*A))
    (hf : let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
          ∀ p : Atom, A^2*r < dist p.1 p.2 →
            Capped ((ν₀).restrict (h.safe ((level) i))) 2
              (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (Real.exp (-31*A)*H))
    (x : UnitTorus) (p : Atom)
    (hu : dist p.1 x < (1/(b.grid.cells ⟨i,hi⟩:ℝ))/2) :
    let S := h.safe ((level) i)
    Capped ((twins W (testing (R₀) x)).restrict (S ×ˢ S)) 2
      (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
        Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) (2*(Real.exp (-31*A)*H)) := by
  intro S
  have hp := s.pos
  have hS : MeasurableSet S := h.safe_meas (s.flat_shot b.grid i).bound
  have hr : 0 < rad := Real.exp_pos _
  have h₀ : 1 ≤ A := by linarith
  have h₁ := pow_le_pow_right₀ h₀ (by decide : (2:ℕ) ≤ 10)
  have h₂ : 10*A^2 ≤ A^11 := by
    rw [show (11:ℕ) = 1+10 by decide,pow_add,pow_one]
    exact mul_le_mul (by linarith) h₁ (sq_nonneg _) hp.le
  have h₆ := dist_triangle p.2 p.1 x
  rw [dist_comm p.2 p.1] at h₆
  exact gap_twice_by (ν:=twins W (testing (R₀) x)) hS (Twin.first _ _) (Twin.second _ _)
    hp h₀ hH (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) h₂ hr
    (b.spin_width hi).1 (h₆.trans (add_le_add le_rfl hu.le))
    (b.gap_close hi hl hd hw hA hθ hθ' hφ hm ha hV hH hh hdec x p) (hf p)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
