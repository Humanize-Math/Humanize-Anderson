import Critical.AnnulusFreeFields
import Critical.TangentSlotDrive
import Critical.AlarmMoveTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplFreshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

namespace Room

variable (h : s.Room w)

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- A coupling on the original sequence of white noises. The whole sequence of
cutoff lengths and every finite prefix of the auxiliary tape move together. -/
theorem translated_tapes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {τ : ℝ} (r : Mesh q.setup N τ)
    (b : ℕ → Cutoff) (x : UnitTorus) :
    ∃ ν : Measure ((ℕ → Ω) × (ℕ → Ω)), MeasurePreserving Prod.fst ν (ν₀) ∧
      MeasurePreserving Prod.snd ν (ν₀) ∧ ∀ᵐ z ∂ν, ∀ n k,
        m.data W φ (b n) r k (restore W z.2) = move x (m.data W φ (b n) r k (restore W z.1)) := by
  let ψ : ℕ → ℕ → UnitTorusMollifier := fun i _ => if i = 0 then φ else m.d.φ
  let ε (i n : ℕ) := if i = 0 then (b n).ε else Real.sqrt (r.t i)
  have he (i n) : 0 < ε i n := by
    unfold ε
    split
    · exact (b n).positive
    · exact Real.sqrt_pos.mpr (r.pos _)
  obtain ⟨ν,h₁,h₂,hν⟩ := FreeSum.translated_fields W ψ he x
  have ha : ∀ᵐ z ∂(ν₀), ∀ n k, ∀ i : Fin (k+2),
      m.data W φ (b n) r k (restore W z) i =
        (ψ i n).sample W (ε i n) (z i) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ?_
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      filter_upwards [Seed.copy_sample W φ 0 (b n).positive] with z hz
      exact (restore_field W φ (b n) z).trans hz
    | succ i =>
      filter_upwards [Seed.copy_sample W m.d.φ (i+1) (Real.sqrt_pos.mpr (r.pos (i+1)))] with z hz
      simpa only [ψ,ε,Fin.val_mk,Nat.succ_ne_zero,if_false] using
        (show m.data W φ (b n) r k (restore W z) ⟨i+1,hi⟩ =
          m.d.φ.sample W (Real.sqrt (r.t (i+1))) (z (i+1)) from hz)
  refine ⟨ν,h₁,h₂,?_⟩
  filter_upwards [hν,h₁.quasiMeasurePreserving.ae ha,h₂.quasiMeasurePreserving.ae ha] with z hz hu hv
  intro n k
  funext i
  rw [move,hu,hv]
  exact hz i n

end Room
end Gauge
end Critical.Shield.Method.Vary
