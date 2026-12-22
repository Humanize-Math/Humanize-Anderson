import PaperAlignment.EarlierNearResidual
import Critical.TangentDuoCrudeTotal

/-! Discard the common exception once for an entire interval and for its two copies. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

variable {K₀ : ℝ}

variable {E S : Set (ℕ → Ω)} {Z : (ℕ → Ω) → ℂ}
  {F G : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsFiniteMeasure μ]

theorem earlier_motion_discard (hA : 1 ≤ A) (hH : 0 ≤ H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hE : MeasurableSet E) (hS : MeasurableSet S)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hZ : Capped ν₀ 256 Z (2*(Real.exp ((historyExponent m+56)*A)*H)))
    (hs : Capped ((ν₀).restrict (S ∩ Eᶜ)) 128 Z F) :
    Capped ((ν₀).restrict S) 128 Z (F+Real.exp (-K₀*A)*H) := by
  refine Capped.crude_total (by decide) hS hE hs (earlier_motion_cut (K:=K) hA hH hK
    (hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le))
    (hZ.mono (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))

theorem earlier_motion_discard_twin (hA : 1 ≤ A) (hH : 0 ≤ H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hE : MeasurableSet E) (hS : MeasurableSet S)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hZ : Capped ν₀ 256 Z (2*(Real.exp ((historyExponent m+56)*A)*H)))
    (ha : MeasurePreserving Prod.fst μ ν₀) (hb : MeasurePreserving Prod.snd μ ν₀)
    (hs : Capped (μ.restrict ((S ∩ Eᶜ) ×ˢ (S ∩ Eᶜ))) 128 (fun z => Z z.1 - Z z.2) G) :
    Capped (μ.restrict (S ×ˢ S)) 128 (fun z => Z z.1 - Z z.2) (G+Real.exp (-K₀*A)*H) := by
  let T : Set ((ℕ → Ω) × (ℕ → Ω)) := Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E
  have ht : MeasurableSet (T : Set ((ℕ → Ω) × (ℕ → Ω))) :=
    (hE.preimage measurable_fst).union (hE.preimage measurable_snd)
  have he : μ.real T ≤ 4*Real.exp (-256*(2*(frozenExponent q m.H K*A))) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [ha.measureReal_preimage hE.nullMeasurableSet,hb.measureReal_preimage hE.nullMeasurableSet]
    linarith only [hp]
  refine Capped.crude_total (by decide) (hS.prod hS) ht ?_ ?_
  · refine hs.mono_measure (Measure.restrict_mono ?_ le_rfl)
    exact fun z hz => ⟨⟨hz.1.1,fun h => hz.2 (.inl h)⟩,hz.1.2,fun h => hz.2 (.inr h)⟩
  have hh (f : ((ℕ → Ω) × (ℕ → Ω)) → (ℕ → Ω)) (hf : MeasurePreserving f μ ν₀) :
      Capped μ 256 (fun z => Z (f z)) (2*(Real.exp ((historyExponent m+56)*A)*H)) := by
    obtain ⟨U,hU,hU'⟩ := hZ
    exact ⟨_,hU.lift f hf,hf.quasiMeasurePreserving.ae hU'⟩
  have hd := (hh Prod.fst ha).sub (hh Prod.snd hb) (by decide)
  exact earlier_motion_cut hA hH hK he (hd.mono (le_of_eq (by ring)))

end Board
end Gauge
end Critical.Shield.Method.Vary