import PaperAlignment.PowerLensContactHeight

/-! No change in moment order for any of the earlier boundary terms, even when
    restricting the true boundary entry to a polynomial union of later gates. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactBoundary : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open scoped ENNReal
variable [HeatRatio]
variable {D γ : ℝ} {a v o i : ℕ}

def LensEarlyControl (d : Board s w N θ M) (X : TangentV) (D : ℝ) (a v o : ℕ) :=
  ∀ {i k} (hi : i ≤ endIndex) (_hk : k ≤ endIndex),
  rad k ≤ A^a*rad i →
  ∀ (y : ℝ), y ≤ -β*A → 16*A^2*rad i ≤ Real.exp y/A^20 →
    ∀ (p : PT) {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)),
      (I.card:ℝ) ≤ A^o → (∀ i ∈ I, d.ScaleGate y (S i)) →
      let e := s.scheduled d.fit d.small hi
      Bound ν₀ 128 ((⋃ i ∈ I, S i).indicator (d.shortRowEntry hσ hi X e.bound e.arc p))
        ((A^v)⁻¹*d.mildFullMajor hσ X D k)

theorem lens_early_control (uσ : σ ≤ 1/100)
    (hr : ContactReady A c γ a (v+o)) (hD : 0 ≤ D)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D))
    (ht : d.ShortTailOrders hσ X 128 D γ c)
    (he : d.LensSmallRates (128*((a:ℝ)+(↑(v+o):ℝ)+3)) (256*(c+4)))
    (hreg : Regime C N θ) (hn : 100 ≤ Real.log N) :
    d.LensEarlyControl hσ X D a v o := by
  intro i k hi hk hy y h₁ h₂ p ι I S hI hS e
  have hf {l} (hl : l ≤ endIndex) := d.contact_peak_finite hσ hp hl
  have hm := (d.floor_le_paperMajor hk X hD hn).trans
    (d.mild_face_full_major hσ X uσ D hk hf)
  have hd : D ≤ Real.exp A * d.mildFullMajor hσ X D k := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hm
    exact hm
  have hH := nonneg_of_mul_nonneg_right (hD.trans hd) (Real.exp_pos _)
  have hb : Bound ν₀ 128 (d.shortRowEntry hσ hi X e.bound e.arc p)
      (d.mildFullPeak hσ hi X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,d.shortRow_measured hσ hi X e.bound e.arc p,?_⟩
    rw [ENNReal.ofReal_toReal (hf hi), Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortRowEntry hσ hi X e.bound e.arc p) 128 ν₀) p
  have hl := d.fit.pos hi
  refine d.contact_gate_old hσ hr hD hH hd hp ht hi e.bound e.arc (by unfold Critical.Budget.a; linarith only [d.radius_upper hi]) ?_ p
    (hb.mono (d.contact_adjust hσ hk hi hD hy)) he h₁ ?_ I S hI hS
  · intro l h
    rw [Real.exp_log hl]
    exact d.fit.site_le hreg h.le hi
  · rwa [Real.exp_log hl]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
