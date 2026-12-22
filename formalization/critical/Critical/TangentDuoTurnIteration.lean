import Critical.TangentDuoTurnLinear
import Critical.TangentDuoTurnSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tubeIterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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
local instance tubeIterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance tubeIterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*turnSites n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)

def turnBack (A θ : ℝ) (o n : ℕ) := (turnCost A o n)^(layers θ (46+o)+1)*A^13

def EarlierPaid (j l o n : ℕ) (X : Column) (H c : ℝ) : Prop :=
    ∀ k < j+1, ∀ e : Ix × Ix, e.1.1.1.val = k →
      sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
      ∀ x, PlatePaid W (sensorRadius s l) A c (H/(Shot.factor A (r₀) w.2.1.2.1 X)) (turnBack A θ o n)
        (b.panelSlot X k x)

theorem turn_iteration (hH : 0 ≤ H)
    (hstep : ∀ k ≤ j, ∀ e : Ix × Ix, e.1.1.1.val = k →
      sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
      j ≤ k+layers θ (46+o) ∧
        ∀ {r : ℝ}, A^13 ≤ r →
          (∀ i < k, ∀ f : Ix × Ix, f.1.1.1.val = i →
            sensorRadius s l < ((pairs₀) (j+1)).radius f.1 →
            ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) r (b.panelSlot X i x)) →
          ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) (turnCost A o n*r)
            (b.panelSlot X k x)) :
    b.EarlierPaid j l o n X H c := by
  have ha := s.pos
  have hpay := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hg : 0 ≤ H/(pay) := by positivity
  let L := layers θ (46+o)
  let δ := j-L
  let T := turnCost A o n
  have ht : 1 ≤ T := by
    unfold T turnCost
    exact le_add_of_nonneg_left (by unfold turnTravel; positivity)
  have grow (i k : ℕ) (hik : i ≤ k) :
      T^i*A^13 ≤ T^k*A^13 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hik) (pow_nonneg ha.le _)
  have top (k : ℕ) (hk : k ≤ j) :
      ∀ e : Ix × Ix, e.1.1.1.val = k →
      sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
      ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) (T^(k+1-δ)*A^13)
        (b.panelSlot X k x) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro e he hv x
      obtain ⟨hl,hs⟩ := hstep k hk e he hv
      have hδ : δ ≤ k := Nat.sub_le_iff_le_add.mpr hl
      rw [show k+1-δ = k-δ+1 by omega,pow_succ',mul_assoc]
      exact hs (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
        (fun i hi f hf hw y => (ih i hi (hi.le.trans hk) f hf hw y).mono hg
          (grow _ _ (Nat.sub_le_sub_right hi δ))) x
  intro k hk₀ e he hv x
  have hk := Nat.le_of_lt_succ hk₀
  have hd : k+1-δ ≤ L+1 := by unfold δ; omega
  have hi := top k hk e he hv x
  exact hi.mono hg (grow _ _ hd)

/- All motion indices from the local time interval receive polynomial
prices on one sensing ball, without charging the later index to itself. -/
set_option maxHeartbeats 1300000 in
theorem turn_stage (hd : DecisionJets W φ m B)
    (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hlend : l+1 = end₁) (hsmall : A^5*Real.exp (-β*A) ≤ 1)
    (hafter : A^o*s.grid.t 0 < s.grid.t (l+1))
    (hA : 28 ≤ A) (hD : |D₀| ≤ A)
    (hβ : β ≤ 1/100000000) (hw : A ≤ -w.1)
    (hθ : θ ≤ 1/5000000000) (hg : 20 ≤ Real.log A)
    (hn : 0 < n) (ho : (span)+46 ≤ o)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A) (hdep : m.dependency ≤ A)
    (hH : (pay) ≤ H) (hc : 45 ≤ c)
    (hgate : Price A (cutRadius o+1) 60) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ i < j+1, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hread : ∀ i ≤ j, ∀ t, Bound ((ν₀).restrict (h.safe ((level) i)))
      128 (b.terminalReading i X t) (A^13*H))
    (hbig : ∀ i, b.PanelWide i X (vr) (pay) (Real.exp A*(pay)) c)
    (hobs : ∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H)
    (hv : ‖(vr)‖ ≤ Real.exp (8*A)*(pay))
    (h₁ : 4/β^2 ≤ Real.exp A)
    (hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (h₃ : A^12 ≤ Real.exp A) (h₄ : Reading.report_bound.choose ≤ Real.exp A)
    (h₅ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (h₆ : ∀ k ≤ j, 1/(h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).S
      ≤ Real.exp (3*A))
    (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hleg : ∀ k ≤ j, let a := h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ k ≤ j, ∀ z, ‖h.jointRate (π₁) ((level) k) z‖ ≤ Real.exp (c*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A)))
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z) (end₁) n o A)
    (henergy : ∀ k ≤ j, h.TerminalPolynomial
      (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc) ((level) k) (c+16))
    (hsamp : ∀ k ≤ j, ∀ i, b.Distant k l o i → b.Sampled j k l i (turnSites n) o X (vr) (pay) H c) :
    b.EarlierPaid j l o (turnSites n) X H c := by
  have ha := s.pos
  have h₀ : 16 ≤ A := by linarith only [hA]
  have h₂ : 0 ≤ c := by linarith only [hc]
  have hpay := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hH₀ := hpay.le.trans hH
  have hθ' : θ ≤ 1 := by linarith only [hθ]
  have hg' : 1 ≤ Real.log A := by linarith only [hg]
  refine b.turn_iteration hH₀ ?_
  intro k hk e hₑ hρ
  have hrel := b.large_radius h₀ hD hₑ hρ
  obtain ⟨pick,hdist,hopt⟩ :=
    b.turn_options hβ hlend (hk.trans (Nat.le_succ j)) hθ hg h₀ hn ho hB hafter hsmall hrel
  have hcut := fun d => b.turn_time hj hl hlend (hk.trans (Nat.le_succ j)) (hdist d) hrel hθ' hg'
  refine ⟨(hcut 0).2.1,?_⟩
  intro r hr' hprev x
  have hr₀ := (one_le_pow₀ (by linarith only [hA] : 1 ≤ A)).trans hr'
  have hface := b.terminal_levels (hk.trans (Nat.le_succ j))
  have hs₀ : (ν₀).real (h.safe ((level) k))ᶜ ≤ Real.exp (-256*((c+64)*A)) :=
    (measureReal_mono (Set.compl_subset_compl.mpr (Shot.later_safe h hface))).trans
      (hs.trans (Real.exp_le_exp.mpr (by linarith only [ha] : -256*((c+65)*A) ≤ -256*((c+64)*A))))
  have hh := b.plate_mean (hbig k) hH (hobs k hk) hs₀ h₂ hacc h₅
  have hcap := b.plate_caps (hbig k) (by linarith only [hc]) hD hv h₀ h₁ hcount hacc (h₆ k hk) h₃ h₄
  obtain ⟨F,hF,hfee,hsource⟩ := henergy k hk
  rw [←mul_assoc 2 (c+16) A] at hfee
  refine b.turn_collect h₀ hD hH₀ hc hr₀ hs hE he
    (fun z hz => turn_compact (hcomp z hz)) hF hfee hh hcap pick
    (fun z hz => hopt z (hcomp z hz)) ?_ x
  intro d
  have hprev' := b.whole_radii (i:=b.panelIndex j (pick d)) (k:=k)
    hw (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc hφ hm hdep hA (hcut d).2.2
  exact b.turn_promote hd (hsamp k hk _ (hdist d)) hH₀ h₀ h₂
    (hcut d).1.le hface hr hgate (fun i hi => hp _ (hi.trans_le (hk.trans (Nat.le_succ _))))
    (fun i hi => hread i (hi.le.trans hk)) hbig hγ hL hγ' hL' hprev'
    (hleg k hk) (hU k hk) hsource hr' hprev

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
