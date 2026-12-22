import Critical.TangentDuoTurnIteration
import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.TangentSlotRanged

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance turnPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



def turnTotal (A θ : ℝ) (o n : ℕ) :=
  (2*(n:ℝ)+1)*(turnTravel A o n*turnBack A θ o n)+1

theorem turnTotal_base (ha : 0 < A) (θ : ℝ) (o n : ℕ) : 1 ≤ turnTotal A θ o n := by
  refine le_add_of_nonneg_left ?_
  unfold turnTravel turnBack turnCost turnTravel
  positivity

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem turn_paid_union (hA : 16 ≤ A)
    {G E F : Set (ℕ → Ω)}
    (hG : (ν₀).real G ≤ Real.exp (-256*((c+65)*A)))
    (hE : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hF : (ν₀).real F ≤ Real.exp (-256*((c+65)*A))) :
    (ν₀).real (G ∪ E ∪ F) ≤ Real.exp (-256*((c+64)*A)) := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hG hE)) hF).trans ?_)
  have hu : 3 ≤ Real.exp (256*A) := by linarith only [Real.add_one_le_exp (256*A),hA]
  rw [show -256*((c+64)*A) = 256*A + -256*((c+65)*A) by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right hu (Real.exp_pos (-256*((c+65)*A))).le]

theorem turn_local_price {F : Set (ℕ → Ω)}
    (hA : 16 ≤ A) (hc : 45 ≤ c) (hH : (pay) ≤ H) (hnear : dist p.1 p.2 ≤ tube)
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A)))
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z) (end₁) n o A)
    (hF : MeasurableSet F) (hf : (ν₀).real F ≤ Real.exp (-256*(2*((c+16)*A))))
    (hbig : b.PanelWide (j+1) X (vr) (pay) (Real.exp A*(pay)) c)
    (hacc : s.Account (Real.exp (2*A)))
    (h₅ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (pick : Fin (2*n+1) → ℕ)
    (hopt : ∀ z : ℕ → Ω, z ∉ E → ∀ x : UnitTorus, ∃ d : Fin (2*n+1),
        h.FrozenVacant z x (300*(tube)) (s.grid.t (pick d+1)/8) (pick d) (before))
    (hprom : ∀ d, b.Forwarded j (j+1) k l (pick d) n o X (vr) (pay) H c
      (turnTravel A o n*turnBack A θ o n) F) :
    PlatePaid W (sensorRadius s l) A c (H/(pay)) (turnTotal A θ o n)
      (fun z => (pay)⁻¹*‖(Reading.report (h.contact (rk).bound (rk).arc).positive (b.earlierMark (j+1) X (vr) (pay) (rk) z) p)‖) := by
  have ha := s.pos
  have hd := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hg := hd.le.trans hH
  choose Y hY hy using (fun d => hprom d p.1)
  have hy₀ := PlatePaid.sum Finset.univ Y (fun d _ => hY d)
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hy₀
  have hs₀ := (h.safe_meas (s.flat_shot b.grid (j+1)).bound).compl
  have hf' := hf.trans (Real.exp_le_exp.mpr (by
    linarith only [ha,mul_le_mul_of_nonneg_right hc ha.le] :
    -256*(2*((c+16)*A)) ≤ -256*((c+65)*A)))
  refine hy₀.ignore (by positivity) ha.le ((hs₀.union hE).union hF)
    (turn_paid_union hA hs he hf') ?_ ?_
  · have hh := PanelWide.row b hbig (rk) p hacc h₅ (by positivity)
    refine (hh.weighted (inv_nonneg.mpr hd.le) (g:=fun z => (pay)⁻¹*‖(Reading.report (h.contact (rk).bound (rk).arc).positive (b.earlierMark (j+1) X (vr) (pay) (rk) z) p)‖)
      (.of_forall fun z => (Real.norm_of_nonneg (by positivity)).le)).mono ?_
    rw [←mul_assoc,show (pay)⁻¹ * Real.exp ((c+13)*A) * (Real.exp A*(pay)) =
        Real.exp ((c+13)*A)*Real.exp A by field_simp; ring,←Real.exp_add,Real.exp_le_exp]
    linarith only [ha]
  filter_upwards [ae_all_iff.mpr hy] with z hz hz'
  have hsz : z ∈ (S₁) := Classical.byContradiction (fun hns => hz' (Or.inl (Or.inl hns)))
  have hzE : z ∉ E := fun he => hz' (Or.inl (Or.inr he))
  obtain ⟨d,hclear⟩ := hopt z hzE p.1
  have hpair := hz d hsz (fun ht => hz' (Or.inr ht)) (hcomp z hzE) hclear p
    (by rw [dist_self];exact (dist_nonneg.trans hnear)) (by rw [dist_comm]; exact hnear)
  have hY₀ : 0 ≤ ∑ i, ‖Y i z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hY₀,Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le)
    (norm_nonneg _)),inv_mul_le_iff₀ hd]
  exact hpair.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun i => ‖Y i z‖) (fun i _ => norm_nonneg _) (Finset.mem_univ d))
    hd.le)

set_option maxHeartbeats 1300000 in
theorem turn_next (hd : DecisionJets W φ m B)
    (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hlend : l+1 = end₁) (hsmall : A^5*Real.exp (-β*A) ≤ 1)
    (hafter : A^o*s.grid.t 0 < s.grid.t (l+1))
    (hA : 28 ≤ A)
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
    (hacc : s.Account (Real.exp (2*A)))
    (h₅ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hleg : let a := h.contact (rk).bound (rk).arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ z, ‖h.jointRate (π₁) ((level) k) z‖ ≤ Real.exp (c*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A)))
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z) (end₁) n o A)
    (henergy : h.TerminalPolynomial
      (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc) ((level) k) (c+16))
    (hsamp : ∀ i, b.Distant k l o i → b.Sampled j k l i (turnSites n) o X (vr) (pay) H c)
    (hprev : b.EarlierPaid j l o (turnSites n) X H c)
    (hk : k ≤ j+1) (hrel : s.grid.t (l+1) ≤ A^46 * rad k^2)
    (hnear : dist p.1 p.2 ≤ tube) :
    PlatePaid W (sensorRadius s l) A c (H/(pay)) (turnTotal A θ o (turnSites n))
      (fun z => (pay)⁻¹*‖(Reading.report (h.contact (rk).bound (rk).arc).positive (b.earlierMark (j+1) X (vr) (pay) (rk) z) p)‖) := by
  have ha := s.pos
  have h₀ : 16 ≤ A := by linarith only [hA]
  have h₂ : 0 ≤ c := by linarith only [hc]
  have hpay := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hH₀ := hpay.le.trans hH
  have hθ' : θ ≤ 1 := by linarith only [hθ]
  have hg' : 1 ≤ Real.log A := by linarith only [hg]
  obtain ⟨pick,hdist,hopt⟩ :=
    b.turn_options hβ hlend hk hθ hg h₀ hn ho hB hafter hsmall hrel
  have hcut := fun d => b.turn_time hj hl hlend hk (hdist d) hrel hθ' hg'
  obtain ⟨F,hF,hfee,hsource⟩ := henergy
  refine b.turn_local_price h₀ hc hH hnear hs hE he
    (fun z hz => turn_compact (hcomp z hz)) hF hfee (hbig _) hacc h₅ pick
    (fun z hz => hopt z (hcomp z hz)) ?_
  intro d
  have hprev' := b.whole_radii (i:=b.panelIndex j (pick d)) (k:=j+1)
    hw (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc hφ hm hdep hA (hcut d).2.2
  have h₉ : 1 ≤ turnCost A o (turnSites n) := by
    unfold turnCost
    exact le_add_of_nonneg_left (by unfold turnTravel; positivity)
  exact b.turn_promote hd (hsamp _ (hdist d)) hH₀ h₀ h₂
    ((hcut d).1.le.trans hk) (b.terminal_levels hk) hr hgate hp
    (fun i hi => hread i (Nat.le_of_lt_succ hi)) hbig hγ hL hγ' hL' hprev'
    hleg hU hsource (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₉)) hprev

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
