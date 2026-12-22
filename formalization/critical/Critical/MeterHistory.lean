import Critical.MeterRecursion
import Critical.MeterRegular

/-! On a simultaneous good event the initial velocity propagates
through every earlier local test and insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

variable {v : Input} {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → UnitTorusOperator}

theorem Differential.through (hd : s.Differential 0 w v E D) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hs : ∀ᵐ z ∂(ν₀).restrict E, ∀ k < j, hw.self_of_nhds.Clean k z) :
    s.Differential j w v E (fun z => hw.self_of_nhds.velocity v z (D z) j) := by
  intro a ha
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hm : Tendsto (fun n => (a n).1+(a n).2 • v) atTop (𝓝 w) := (offsets_move v).comp ha
  have ht : Tendsto (fun n => (a n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (ha.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, (a n).2 ≠ 0 := ha.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hm.eventually hw).and (hb.eventually hw))
  let l (n : ℕ) := n+N
  have hl : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let x (n : ℕ) := (a (l n)).1 + (a (l n)).2 • v
  let y (n : ℕ) := (a (l n)).1
  let θ (n : ℕ) := (a (l n)).2
  have hx (n : ℕ) : s.Room (x n) := (hN (l n) (Nat.le_add_left _ _)).1
  have hy (n : ℕ) : s.Room (y n) := (hN (l n) (Nat.le_add_left _ _)).2
  have hc : Chord θ x y w v := Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  filter_upwards [hd a ha,hs,ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw hm),
    ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw hb)] with z hz hs' h₁ h₂
  have hp : Chord θ (fun n => s.potentialAt 0 (x n) z) (fun n => s.potentialAt 0 (y n) z)
      (s.potentialAt 0 w z) (D z) := ⟨hc.ne,h₁.comp hl,h₂.comp hl,hz.comp hl⟩
  exact (tendsto_add_atTop_iff_nat N).mp
    (velocity_chord hw.self_of_nhds z hx hy hc hp hj hs').vel

end Gauge
end Critical.Shield.Method.Vary
