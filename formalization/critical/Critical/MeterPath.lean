import Critical.MeterInitial

/-! The physical variation of every stage on a region where the sample
is not clipped and all earlier switches are regular. -/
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

open RollingNoise.Six

variable {v : Input} {Z : (ℕ → Ω) → Scales A} {E : Set (ℕ → Ω)}

theorem surfaces (s : Gauge W φ m B A) :
    ∃ Z : (ℕ → Ω) → Scales A, Coupled φ (Seed.copy W 0) Z :=
  slope_noise φ (Real.exp_pos (-(A+2))) (Seed.copy W 0)
    (Real.exp_le_one_iff.mpr (by linarith only [s.pos]))

theorem initial_differential (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hc : Coupled φ (Seed.copy W 0) Z)
    (hd : ∀ᵐ z ∂(ν₀).restrict E, hw.self_of_nhds.Dry z) :
    s.Differential 0 w v E (hw.self_of_nhds.initialJet v Z) := by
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
  have hc' : Chord θ x y w v := Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  filter_upwards [hd,ae_restrict_of_ae (hw.self_of_nhds.raw_chord hc hx hy hc')] with z hz hs
  exact (tendsto_add_atTop_iff_nat N).mp
    (hw.self_of_nhds.initial_chord hx hy hc' hz hs)

def Room.good (h : s.Room w) (j : ℕ) (z : ℕ → Ω) := h.Dry z ∧ ∀ k < j, h.Clean k z

def Room.jet (h : s.Room w) (v : Input) (Z : (ℕ → Ω) → Scales A)
    (j : ℕ) (z : ℕ → Ω) := h.velocity v z (h.initialJet v Z z) j

theorem path_differential (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hc : Coupled φ (Seed.copy W 0) Z) (hj : j ≤ s.grid.k)
    (hd : ∀ᵐ z ∂(ν₀).restrict E, hw.self_of_nhds.good j z) :
    s.Differential j w v E (hw.self_of_nhds.jet v Z j) :=
  (initial_differential v hw hc (hd.mono (fun _ hz => hz.1))).through hw hj
    (hd.mono (fun _ hz => hz.2))

end Gauge
end Critical.Shield.Method.Vary
