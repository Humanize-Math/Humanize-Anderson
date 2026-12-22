import Critical.SpatialRestartOrbitLens
import Critical.TangentDuoProgram

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitIceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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


namespace Room
open Cubic.Warm
def frostLive (h : s.Room w) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (v : Input) (U : (ℕ → Ω) → UnitTorusOperator) (a : ℝ) (p : Ends) (z : ℕ → Ω) :=
  let q := h.contact hl ht;
  -⟪q.G z (Shot.frostPulse q p.1),
    (Shot.markedLeg q z v.2.1 (h.correctedJet U a l v z)) (Shot.frostPulse q p.2)⟫_ℂ
end Room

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
local instance orbitIceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitIceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


def frostChange (a : Contact (ℕ → Ω) β) (U V : Z₀ → Op) (p : Ends) (z : Z₀) :=
  ⟪a.G z (frostPulse a p.1),(V z - U z) (a.G z (frostPulse a p.2))⟫_ℂ

theorem frost_identity (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (z : Z₀) :
    let q := h.contact hl ht
    let o := h.contact r.bound r.arc
    let f := fun x z => returned q o z (frostPulse q x)
    h.frostLive hl ht v ((b.terminalMotion k X).response l) a p z =
      b.earlierRead k X v a r (f p.1) (f p.2) z -
      frostChange q (b.earlierJet k X v a (s.grid.firstFace y))
        (b.earlierJet k X v a l) p z := by
  intro q o f
  refine Eq.trans (Shot.entry q z v.2.1 (b.earlierJet k X v a l z)
    (frostPulse q p.1) (frostPulse q p.2)).symm ?_
  exact Shot.restart q o z (q.principal.trans o.principal.symm) v.2.1
    (b.earlierJet k X v a l z) (b.earlierJet k X v a (s.grid.firstFace y) z)
    (frostPulse q p.1) (frostPulse q p.2)


variable {b}

theorem EarlierSize.frost_move (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (hil : i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, FrostLeg (h.contact hl ht) z x A T γ)
    (hμ : μ ≤ ν₀)
    (hr : ∀ᵐ z ∂μ, z ∈ h.safe l ∧
      Rest h i l p.2 (A^2*Real.exp t) z) :
    let q := h.contact hl ht
    Capped μ 128 (frostChange q (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      ((T/q.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro o
  obtain ⟨Y,hY,hy⟩ := (hv.2 l hl).sub (hv.2 i (hil.trans hl)) (by decide)
  have hc : 0 ≤ (T/o.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hμ).weighted hc ?_)
  filter_upwards [hr,ae_mono hμ hy,ae_mono hμ
      (b.terminal_calm hd hs hil hl k X v a p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := b.earlierJet k X v a l z - b.earlierJet k X v a i z
  obtain ⟨f,hv',he⟩ := (hp z p.2).2
  have hh : Real.sqrt (h.contact hl ht).S = Real.exp t := by
    change Real.sqrt (RealAxis.HeatSymbol.time (-t)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.sqrt_sq (Real.exp_pos _).le]
  rw [hh] at hv'
  have he₁ : D (f:H₀) = 0 := by
    unfold D earlierJet
    rw [ContinuousLinearMap.sub_apply,(hf hz.1 hz.2 f hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (o.G z (frostPulse o p.2)-(f:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold frostChange
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold o
  ring


theorem EarlierSize.frost_approx (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (r : s.Shot y)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : s.grid.firstFace y ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2) (hu : Real.exp t ≤ 1)
    {D T γ ε L κ : ℝ} (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, FrostLeg (h.contact hl ht) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (h.contact r.bound r.arc).positive)
      (frostExit (h.contact hl ht) (h.contact r.bound r.arc) x z) x (Real.exp t) κ (L/(h.contact r.bound r.arc).S^2))
    (hpatch : ∀ {x z}, Rest h (s.grid.firstFace y) l x (A^2*Real.exp t) z →
      let q := h.contact hl ht
      let o := h.contact r.bound r.arc
      ‖returned q o z (frostPulse q x) - frostExit q o x z‖ ≤
        D*A/o.S^2*Real.exp (-(γ*A^2))) :
    let q := h.contact hl ht
    let o := h.contact r.bound r.arc
    let Q := terminalCalm h (s.grid.firstFace y) l p.1 t
    Capped ((ν₀).restrict Q) 128 (fun z => h.frostLive hl ht v ((b.terminalMotion k X).response l) a p z -
      b.earlierRead k X v a r (frostExit q o p.1) (frostExit q o p.2) z)
      (liveError A c H (D+L) γ T ε o.S q.S) := by
  intro q o Q
  let f := fun x z => returned q o z (frostPulse q x)
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hl _ _
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : dist x p.1 ≤ A^3*Real.exp t/2) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖frostExit q o x z‖ ≤ (D+L)*A/o.S^2 ∧
        ‖f x z - frostExit q o x z‖ ≤ (D+L)*A/o.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := s.pos
    have hh := hpatch (terminalCalm_shift hx hz)
    constructor
    · exact ((hf x z).bound (Real.exp_pos _) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [s.large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by rw [dist_self];have := s.pos;positivity)
  have hp₂ := hh p.2 (by rw [dist_comm]; exact hxy)
  have hc := hv.cross r hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=frostExit q o p.1) (G':=frostExit q o p.2) hp₁ hp₂
  have ht' := hv.frost_move hd hs hil hl ht p hp hm
    ((ae_restrict_mem hQ).mono fun _ hz => ⟨hz.1,terminalCalm_shift
      ((dist_comm _ _).le.trans hxy) hz⟩)
  refine (hc.sub ht' (by decide)).major ?_
  filter_upwards with z
  rw [b.frost_identity k X v a r hl ht p z]
  exact le_of_eq (congrArg norm (sub_right_comm _ _ _))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
