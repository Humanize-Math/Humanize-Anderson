import Critical.TangentDuoSpinAlarms
import Critical.SpatialRestartRelayMix
import Critical.TangentDuoTrace
import Critical.SpatialRestartMacroCalm
import Critical.SpatialRestartOrbitTerminalPressure
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable (d : FlatBoard h θ D₀)
local notation "Ix" => Tag d.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => d.grid.part.count
local notation "level" => fun i => s.grid.firstFace (d.grid.atTime i)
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
local notation "pairs₀" => FlatTape.pairSet d.grid d.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance duoSpinPulseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPulseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => d.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {k l : ℕ}
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
local notation "rad" => d.grid.scale
local notation "rk" => s.flat_shot d.grid
theorem spin_change (hd : DecisionJets W φ m B) (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    {ν : Measure (ℕ → Ω)} (i k : ℕ)
    (hv : d.EarlierSize k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c)
    (hil : (level) i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, WarmLeg (h.contact hl ht) z x A T γ)
    (hν : ν ≤ ν₀)
    (hr : ∀ᵐ z ∂ν, z ∈ h.safe l ∧
      Rest h ((level) i) l p.2 (A^2*Real.exp t) z) :
    let a := h.contact hl ht
    Capped ν 128 (pulseChange a (d.earlierJet k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i)) (d.earlierJet k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) l) p)
      ((T/a.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro a
  obtain ⟨Y,hY,hy⟩ := (hv.2 l hl).sub (hv.2 _ (hil.trans hl)) (by decide)
  have hc : 0 ≤ (T/a.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hν).weighted hc ?_)
  filter_upwards [hr,ae_mono hν hy,ae_mono hν
      (d.terminal_calm hd hs hil hl k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := d.earlierJet k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) l z - d.earlierJet k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z
  obtain ⟨v,hv',he⟩ := (hp z p.2).2
  have ha : (h.contact hl ht).S = (Real.exp t)^2 := by
    change Real.exp (- -t)^2 = _
    rw [neg_neg]
  rw [ha,Real.sqrt_sq (Real.exp_pos _).le] at hv'
  have he₁ : D (v:H₀) = 0 := by
    unfold D earlierJet
    rw [ContinuousLinearMap.sub_apply,(hf hz.1 hz.2 v hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (a.G z (normalPulse a p.2)-(v:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold pulseChange
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring

theorem spin_regroup (i k j : ℕ) (p : Ends) (z : Z₀) :
    let a := d.front k
    let b := d.front i
    let f := fun x z => returned a b z (normalPulse a x)
    (((a.base^2:ℝ):ℂ)*⟪normalPulse a p.1,d.earlierMark j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk k) z (normalPulse a p.2)⟫_ℂ) =
      d.earlierRead j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) (f p.1) (f p.2) z -
      pulseChange a (d.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i)) (d.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) k)) p z := by
  intro a b f
  have h₀₀ : a.a = b.a := by rfl
  have he : a.b.ref.D = b.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D h₀₀).trans b.principal.symm)
  exact Shot.restart a b z he (forward (r₀) w.2.1.2.1 X).2.1
    (d.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) k) z) (d.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z)
    (normalPulse a p.1) (normalPulse a p.2)

theorem spin_approx (hd : DecisionJets W φ m B) (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (i k j : ℕ)
    (hv : d.EarlierSize j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : (level) i ≤ (level) k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ h.safe ((level) k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest h ((level) i) ((level) k) x (A^2*rad k) z)
    (hu : rad k ≤ 1) {D T γ ε L κ : ℝ}
    (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, WarmLeg (d.front k) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (d.front i).positive)
      (chilled (d.front k) (d.front i) x z) x (rad k) κ (L/(d.front i).S^2))
    (hpatch : ∀ {x z}, Rest h ((level) i) ((level) k) x (A^2*rad k) z →
      let a := d.front k
      let b := d.front i
      ‖returned a b z (normalPulse a x) - chilled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))) :
    let a := d.front k
    let b := d.front i
    let g := d.earlierRead j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) (chilled a b p.1) (chilled a b p.2)
    Capped ((ν₀).restrict Q) 128 (fun z =>
      Reading.report a.positive (d.earlierMark j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk k) z) p - ((a.S^3:ℝ):ℂ)*g z)
      (liveError A c H (D+L) γ T ε b.S ((rad k)^2)) := by
  intro a b g
  let f := fun x z => returned a b z (normalPulse a x)
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖chilled a b x z‖ ≤ (D+L)*A/b.S^2 ∧
        ‖f x z - chilled a b x z‖ ≤ (D+L)*A/b.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := s.pos
    have hh := hpatch (hrest z hz x hx)
    constructor
    · exact ((hf x z).bound (Real.exp_pos (d.grid.atTime k)) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [s.large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by simp)
  have hp₂ := hh p.2 (by simp)
  have hc := hv.cross (rk i) hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=chilled a b p.1) (G':=chilled a b p.2) hp₁ hp₂
  have hsk : a.S = (rad k)^2 := d.front_radius k
  let sk := rk k
  have ht' := d.spin_change hd hs i j hv hil sk.bound sk.arc p hp hm
    ((ae_restrict_mem hQ).mono fun z hz => ⟨hsafe hz,hrest z hz p.2 (by simp)⟩)
  rw [← hsk]
  refine (hc.sub ht' (by decide)).major ?_
  exact .of_forall fun z => by
    rw [report_normal, d.spin_regroup i k j (X:=X) p z,←mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]
    have he : a.S ≤ 1 := hsk.trans_le (pow_le_one₀ (Real.exp_pos (d.grid.atTime k)).le hu)
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ a.positive.le he)).trans_eq ?_
    exact congrArg norm (sub_right_comm _ _ _)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
