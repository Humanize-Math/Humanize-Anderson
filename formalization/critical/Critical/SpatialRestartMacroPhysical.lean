import Critical.SpatialRestartMacroWindow
import Critical.OriginFieldCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000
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
open Cubic.Warm Even Even.Pieces Board
open Alarm.OffBall
variable {F D₁ c t H : ℝ} {i l : ℕ} {p : Ends}

open Alarm.Selection
variable [StandardBorelSpace Ω]

/-- At the original cutoff the activation estimate uses the same sampling
course, including its last shortened interval. -/
theorem physical_inner (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : ℕ)
    (hf : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) → l < s.grid.k →
      ∀ {t : ℝ}, t ∈ s.grid.arc l →
      ∀ {N θ θ' c F H D₁ : ℝ},
      1 ≤ N → N ≤ A → A ≤ 2*N → θ' ≤ θ → θ ≤ 1 → 0 ≤ θ →
      160 ≤ F → 0 < c → c*D₁ ≤ β/128 → 0 ≤ H →
      ∀ {X : (ℕ → Ω) → ℂ} {p : Ends},
        Capped ((ν₀).restrict (h.safe l)) 8 X (Real.exp (β*A/128)*H/(radiusTime t)^3) →
        h.QuietWindow d l X p N θ θ' c F t H D₁ →
        InnerWindow W (h.safe l) X p N θ c F (radiusTime t)
          (Cubic.Warm.reach N*H/(radiusTime t)^3/2) (D₁*A*Real.exp t) := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) hf hh hb hδ hu hT)
  filter_upwards [hh₀] with R hr
  filter_upwards [hr] with J hj
  filter_upwards [hj,terminal_inner (W:=W) (φ:=φ) (B:=B) m d] with A ha he s x h hs hy l hl hi t ht
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  specialize ha s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at ha
  have hv : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    ha s le_rfl rfl hs p le_rfl hy
  intro N θ θ' c F H D₁ hn hna hh₁ ht₁ ht₂ ht₃ hf' hc hc' hH X p'
  exact he h hi ht (fun j hj => hv j (hj.trans_le hl)) hn hna hh₁ ht₁ ht₂ ht₃ hf' hc hc' hH

end Room
end Gauge
end Critical.Shield.Method.Vary
