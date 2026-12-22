import Critical.SpatialRestartMacroLinear
import Critical.SpatialRestartMacroRing
import Critical.TangentDuoLater

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoShieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoShieldSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoShieldBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)


theorem terminal_outer (k : ℕ) (X : Column) (hi : i < s.grid.k)
    (ht : t ∈ s.grid.arc i) (hscale : h.RingScale hi.le ht γ L)
    (hγ : 54000+2*c ≤ γ) (hH : 0 ≤ H) (hv : ‖v‖ ≤ Real.exp (c*A)*H)
    (htj : Capped ν₀ 128 (h.correctedJet ((b.terminalMotion k X).response i) a i v)
      (2*Real.exp (c*A)*H)) (p : Ends) (hfar : 32769*(w₀) < dist p.1 p.2) :
    Capped ((ν₀).restrict (h.safe i)) 4
      (h.terminalLive hi.le ht v ((b.terminalMotion k X).response i) a p)
      (Real.exp (-320*A)*H/4) := by
  have hh : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
  obtain ⟨Y,hY,hy⟩ := htj
  let g := Real.exp (c*A)*H
  have hc : Bound ν₀ 128 (fun z => g + Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=g) (Real.norm_of_nonneg (by unfold g; positivity)).le).add hY
      (by decide)).mono (by unfold g;linarith)
  have hz : Bound ν₀ 4 (fun z => g+Y z) (3*Real.exp (c*A)*H) := hc.limit (by decide)
  refine Capped.mono ?_ (ringFee_price (by linarith only [s.large] : 1 ≤ A) hγ hH)
  have hh' : 0 ≤ 3*Real.exp (c*A)*H := by positivity
  have hz' := hz.mono (le_add_of_nonneg_right hh')
  refine (hz'.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' (h.safe_meas hi.le)]
  filter_upwards [hy,b.terminal_reach k X v a hi] with z hz hreach he
  exact (terminal_distant (p:=p) hi ht hscale (hreach he) hfar).trans
    (mul_le_mul_of_nonneg_left ((add_le_add hh hz).trans (le_abs_self _)) (ringFee_pos A γ))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_tariff {F u : ℝ} (hn : 1 ≤ N) (ha : N ≤ A)
    (hn₀ : 0 < u) (hu : u ≤ 1) (hh : 0 ≤ H) :
    Real.exp (-320*A)*H ≤ Cubic.Warm.reach N * H/u^3 ∧
    ∀ R, Real.exp (-320*A)*H ≤ Cubic.Warm.reach N*H/u^3/2 * Cubic.Warm.loss N c F u R := by
  have h₀ : H ≤ Cubic.Warm.reach N * H / u^3 :=
    (le_mul_of_one_le_left hh (show 1 ≤ Cubic.Warm.reach N from Real.one_le_rpow hn (by norm_num))).trans
      (le_div_self (by unfold Cubic.Warm.reach;have := zero_le_one.trans hn;positivity)
        (pow_pos hn₀ _) (pow_le_one₀ hn₀.le hu))
  constructor
  · exact (mul_le_of_le_one_left hh (Real.exp_le_one_iff.mpr (by linarith only [hn,ha]))).trans h₀
  intro R
  have hN := zero_le_one.trans hn
  have hl : 2*Real.exp (-320*A) ≤ Cubic.Warm.loss N c F u R := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity) :
      Real.exp (-(300*N)) ≤ Cubic.Warm.loss N c F u R)
    calc
      _ ≤ Real.exp 1 * Real.exp (-320*A) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith only [ha,hn]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),
    ← mul_assoc, mul_comm (Cubic.Warm.reach N*H / _)]
  exact mul_le_mul hl h₀ hh ((by positivity : 0 ≤ 2*Real.exp (-320*A)).trans hl)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
