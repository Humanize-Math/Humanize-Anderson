import Critical.SpatialRestartMacroCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance macroLinearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroLinearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

/-- The diagonal comparison on a cut subprobability only uses the two
one-tape moments and agreement of the active derivative in the interior. -/
theorem terminal_linear (hd : DecisionJets W φ m B) (k : ℕ) (X : Column)
    (hw : A ≤ -w.1) (hi : i < s.grid.k) (hh : (level) k ≤ i)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (ht : t ∈ s.grid.arc i) (hscale : h.RingScale hi.le ht γ L)
    (hL : 1 ≤ L) (hdep : 20*m.dependency ≤ 163850*L)
    (hγ : 54000+2*c ≤ γ) (hH : 0 ≤ H)
    (hv : ‖v‖ ≤ Real.exp (c*A)*H)
    (htj : Capped ν₀ 128 (h.correctedJet ((b.terminalMotion k X).response i) a i v)
      (2*Real.exp (c*A)*H)) (p : Ends)
    (hR : dist p.1 p.2 ≤ 32769*(w₀) → 163850*(w₀) ≤ R) :
    let S := h.safe i
    let V := h.terminalLive hi.le ht v ((b.terminalMotion k X).response i) a p
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => V z.1 - V z.2) (Real.exp (-320*A)*H/4) := by
  intro S V
  let U := Metric.closedBall p.1 R
  let μ := twins W U
  have hm₀ := (OffBall.rawInfo W U).le
  have h₁ := Twin.first ν₀ hm₀
  have h₂ := Twin.second ν₀ hm₀
  have hk : ‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
  obtain ⟨Y,hY,hy⟩ := htj
  let g := Real.exp (c*A)*H
  have hc : Bound ν₀ 128 (fun z => g + Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=g) (Real.norm_of_nonneg (by unfold g; positivity)).le).add hY
      (by decide)).mono (by unfold g;linarith)
  let Z := fun z => g+Y z
  have hz : Bound ν₀ 4 Z (3*Real.exp (c*A)*H) := hc.limit (by decide)
  have hy' : Bound μ 4 (fun z => Z z.1 + Z z.2)
      (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H) :=
    (hz.lift _ h₁).add (hz.lift _ h₂) (by decide)
  refine Capped.mono ?_ (ringFee_price (by linarith only [s.large] : 1 ≤ A) hγ hH)
  refine (hy'.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' ((h.safe_meas hi.le).prod (h.safe_meas hi.le))]
  have hl := b.terminal_reach k X v a hi
  have hm' := h₁.quasiMeasurePreserving.ae (hy.and hl)
  have hn' := h₂.quasiMeasurePreserving.ae (hy.and hl)
  by_cases he : dist p.1 p.2 ≤ 32769*(w₀)
  · obtain ⟨hl,hu,hw'⟩ := b.terminal_core hw hi ht hh hφ hm hL hdep (hR he)
    have h₃ : 8*φ.radius ≤ 4*A := by linarith only [s.pos,hφ]
    have h₄ : 4*m.d.φ.radius ≤ 4*A := by linarith only [s.pos,hm]
    filter_upwards [hm',hn',b.terminal_steps hd k X hi hw b.terminal_window_short h₃ h₄
      p.1 v hl hu hw']
      with z hq hf hz' hsafe
    have heq : ∀ u : H₀, Inside u p.1 (R/5) →
        h.correctedJet ((b.terminalMotion k X).response i) a i v z.1 u =
        h.correctedJet ((b.terminalMotion k X).response i) a i v z.2 u := by
      intro u hu
      obtain ⟨h₃,h₄⟩ := hz'.2 hsafe.1 hsafe.2 u hu
      simp only [correctedJet,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,h₃,h₄]
    refine (terminal_local hi ht hscale (hR he) he hz'.1 heq).trans
      (mul_le_mul_of_nonneg_left ?_ (ringFee_pos A γ))
    refine le_trans ?_ (show Z z.1 + Z z.2 ≤ ‖Z z.1 + Z z.2‖ from le_abs_self _)
    unfold Z g
    linarith only [hq.1,hf.1,hk,norm_nonneg (kinetic v.2.1)]
  filter_upwards [hm',hn'] with z hq hf hsafe
  have hx := lt_of_not_ge he
  refine (norm_sub_le _ _).trans ((add_le_add
    (terminal_distant hi ht hscale (hq.2 hsafe.1) hx)
    (terminal_distant hi ht hscale (hf.2 hsafe.2) hx)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hk hq.1) (add_le_add hk hf.1)).trans
    (le_abs_self _)) (ringFee_pos A γ)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
