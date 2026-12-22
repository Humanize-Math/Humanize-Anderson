import Critical.SpatialRestartMacroCalm
import Critical.SpatialRestartMacroLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroClearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroClearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroClearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_trim (hi : i < s.grid.k) (ha : m.dependency ≤ A)
    (hR : 0 < R) (hu : i = 0 ∨ A^8*(t₀) ≤ R) :
    0 < R/5 + (cost₀) ∧ 10*(cost₀) ≤ R := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  refine ⟨by positivity,?_⟩
  rcases hu with rfl|hu
  · simpa only [Method.cost,Finset.range_zero,Finset.sum_empty,mul_zero] using hR.le
  have hb : (cost₀) ≤ A^2*(t₀) := by
    have := s.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul ((mul_le_mul ha (Nat.floor_le s.pos.le) (Nat.cast_nonneg _) s.pos.le).trans_eq
        (sq A).symm) (Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ _) hi))
        (Real.sqrt_nonneg _) (sq_nonneg _)
  have h₁ : 1 ≤ A := by linarith only [s.large]
  have hw : 10*A^2 ≤ A^8 :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 10 ≤ A)
      (sq_nonneg _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ h₁ (by decide))
  linarith only [hb,hu,mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (s.grid.t (i+1)))]

/-- At mesoscopic radii the cost of the old part of the path fits inside the ball.
The last logarithmically many layers preserve both entries when no insertions occur. -/
theorem terminal_clear (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (hw : A ≤ -w.1) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hh : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm : m.d.φ.radius ≤ (r₁)) (ha : m.dependency ≤ A)
    (hR : 80*(r₁)*Real.exp t ≤ R) (x : UnitTorus) :
    ∃ i ≤ l, s.grid.t l ≤ A^20*s.grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A ∧
      ∀ᵐ z ∂twins W (testing R x),
        z.1 ∈ h.safe l → z.2 ∈ h.safe l →
        Rest h i l x (R/5) z.1 → Rest h i l x (R/5) z.2 →
        ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
          s.potentialAt l w z.1 (u:H₀) = s.potentialAt l w z.2 (u:H₀) ∧
          h.correctedJet ((b.terminalMotion k X).response l) a l v z.1 (u:H₀) =
          h.correctedJet ((b.terminalMotion k X).response l) a l v z.2 (u:H₀) := by
  obtain ⟨h₁,hr,hp,hn⟩ := b.terminal_local_cell hw hl ht hh hθ hφ hm hR
  obtain ⟨i,hi,hu,hv,hz⟩ := cut_grid s hl h₁
  refine ⟨i,hi,hv,hz,?_⟩
  obtain ⟨ht',hc⟩ := terminal_trim (hi.trans_lt hl) ha hr hu
  have htw := b.terminal_steps hd k X (hi.trans_lt hl) hw (b.terminal_span hθ)
    (by linarith only [hφ]) (by linarith only [hm]) x v ht'
    (show _ ≤ R by linarith only [hp i hi,hc,hr]) hn
  let hU := (OffBall.rawInfo W (testing R x)).le
  have he := b.terminal_calm hd hs hi hl.le k X v a x (R/5)
  have hsafe : h.safe l ⊆ h.safe i := Shot.later_safe h hi
  filter_upwards [htw,(Twin.first ν₀ hU).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae he] with z hq h₂ h₃
  intro hv₁ hv₂ hr₁ hr₂ u hu
  obtain ⟨he₁,he₂⟩ := h₂ hv₁ hr₁ u hu
  obtain ⟨he₃,he₄⟩ := h₃ hv₂ hr₂ u hu
  obtain ⟨hp',hq'⟩ := hq.2 (hsafe hv₁) (hsafe hv₂) (u:H₀) hu
  refine ⟨he₁.trans ((hq.1 (u:H₀) hu).trans he₃.symm),he₂.trans (Eq.trans ?_ he₄.symm)⟩
  simp only [correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,hq',hp']

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
