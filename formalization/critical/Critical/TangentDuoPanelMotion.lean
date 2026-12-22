import Critical.TangentDuoPanelOrigin
import Critical.TangentDuoPanelAverage
import Critical.SpatialRestartMacroSpread

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance routePanelMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_volume (ht : 1 ≤ θ*Real.log A) :
    volumePrice (endIndex) (annulus A θ) (A^2) ≤ A^17 := by
  have ha := s.large
  have he := s.pos
  have hu : (2:ℝ)*annulus A θ ≤ A := by
    unfold annulus
    have hs := Nat.floor_le (by positivity : 0 ≤ A^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le b.grid.fit.positive.le
      (show θ/2 ≤ 1 by linarith only [b.grid.fit.power_le])).trans_eq (Real.rpow_one A)
    linarith only [hs,hq]
  have h₁ : 2*A^2+1 ≤ A^3/2 := by
    nlinarith only [ha, mul_le_mul_of_nonneg_right ha (sq_nonneg A)]
  refine (mul_le_mul (b.grid.number q.beta ht) (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 4)
    (pow_le_pow_left₀ (by positivity) hu 4) (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  linarith only [show 0 ≤ A^17 by positivity]

theorem panel_motion (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (ht : 1 ≤ θ*Real.log A)
    (hb : ∀ i < k, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hl : l ≤ s.grid.k) (hs : ‖push (last) (h.channels l)‖ ≤ A/s.startTime)
    (hp : p' ≠ 0) (hD : 0 ≤ D)
    (hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((b.terminalWalk X k i).read t) (D/(σ₀))) :
    Even.Capped ν₀ (2*p') (b.terminalValue k X (b.terminalWalk X k) l)
      (prefixRate m l * ((A^17 * (A/s.startTime)) *
        (Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.pairCost p'*(D+D)))))) := by
  let V := b.terminalMotion k X
  have ha := s.pos
  have hu : 0 < σ₀ := Shot.factor_pos A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
  have hr : 0 ≤ Even.pairCost p' := zero_le_one.trans (Even.pairCost_one p')
  have hv := b.panel_volume ht
  let den (i : Fin (endIndex)) := (s.flat_shot b.grid i).denominator h
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  let a := h.channels (last)
  let c := h.channels l
  have h₁ : ∀ i, Real.exp (-(4*A)) ≤ |den i| :=
    fun i => (s.flat_shot b.grid i).denominator_lower h
  have h₂ : ∀ i : Fin (endIndex), i.val < k → |Lattice.mass (annulus A θ) / den i| ≤ 4*A := by
    intro i hi
    have hx : (1:ℝ) ≤ annulus A θ := by exact_mod_cast b.ready.annulus
    have hy : Lattice.mass (annulus A θ) ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (by linarith only [hx] : 1 ≤ (2:ℝ)*annulus A θ))
    rw [abs_div,abs_of_nonneg (by unfold Lattice.mass; positivity : 0 ≤ Lattice.mass (annulus A θ))]
    exact (div_le_div₀ zero_le_one hy (by positivity) (hb i hi)).trans (by
      field_simp)
  have he := panel_average W k (ρ:=(V.offset:Measure UnitTorus)) (n:=last)
    («level»:=fun i => s.grid.firstFace (b.grid.atTime i)) (den:=den) (hd:=h₁) (c:=c)
    b.ready Y a (sq_pos_of_pos ha) b.terminal_window (b.terminal_channel hw hφ hm hl) hp
    (div_nonneg hD hu.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha.le)
    (fun i t hi => hq i.1.1 hi (place i t)) h₂ (by linarith only [s.large])
  have hg := prefixRate_nn m l
  refine (he.capped.weighted (mul_nonneg hu.le hg) ?_).mono ?_
  · filter_upwards [h.prefix_cost (coord ((last)+1)) hl] with z hz
    change ‖σ₀ • V.response l z‖ ≤ _
    refine (_root_.norm_smul_le (σ₀) (V.response l z)).trans ?_
    rw [Real.norm_of_nonneg hu.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz _) hu.le
  let f := Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.pairCost p'*(D+D)))
  have hf : 0 ≤ f := by unfold f; positivity
  have hd := s.startTime_pos
  refine le_trans (b:=prefixRate m l * ((volumePrice (endIndex) (annulus A θ) (A^2) *
    ‖push (last) c‖)*f)) (le_of_eq ?_) ?_
  · change σ₀ * prefixRate m l * ((volumePrice (endIndex) (annulus A θ) (A^2) * ‖push (last) c‖) *
      (Real.exp (8*A/(2*p')) * (4*A * ((D/σ₀+D/σ₀)+Even.pairCost p'*(D/σ₀+D/σ₀))))) = _
    unfold f
    field_simp
    ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hv hs (norm_nonneg (push (last) c)) (by positivity)) hf) hg


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

