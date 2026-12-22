import Critical.MeterInitialJet

/-! Initial-layer derivatives along signed changes of cutoff, mass,
strength and kinetic coefficients. -/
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

variable {θ : ℕ → ℝ} {a b : ℕ → Input} {v : Input} {Z : (ℕ → Ω) → Scales A}

namespace Room

private theorem scale_chord (h : s.Room w)
    (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n)) (ch : Chord θ a b w v) :
    Chord θ (fun n => ((ha n).indexScale:ℝ)) (fun n => ((hb n).indexScale:ℝ))
      (h.indexScale:ℝ) (v.1*Real.exp w.1) := by
  have hh (u : Input) (g : s.Room u) : (g.indexScale:ℝ) = Real.exp u.1 := by
    change g.data.i.ε = _
    rw [data,record_scale,neg_neg]
  simp_rw [hh]
  have h₁ : Chord θ (fun n => (a n).1) (fun n => (b n).1) w.1 v.1 :=
    ⟨ch.ne,ch.fst.fst_nhds,ch.snd.fst_nhds,ch.vel.fst_nhds⟩
  exact h₁.map (Real.hasStrictDerivAt_exp w.1).hasStrictFDerivAt

private theorem weighted {x y : ℕ → Field} {f d : Field}
    {g k : ℕ → ℝ} {u t : ℝ} (hg : Chord θ g k u t) (hx : Chord θ x y f d) :
    Chord θ (fun n => g n • retain (x n)) (fun n => k n • retain (y n))
      (u • retain f) (t • retain f + u • retain d) := by
  have hy := hx.map retain.hasStrictFDerivAt
  refine ⟨hg.ne,hg.fst.smul hy.fst,hg.snd.smul hy.snd,?_⟩
  apply ((hg.vel.smul hy.fst).add (hg.snd.smul hy.vel)).congr
  intro n
  rw [smul_assoc,smul_comm (k n),← smul_add,sub_smul,smul_sub,sub_add_sub_cancel]

theorem raw_chord (h : s.Room w) (hc : Coupled φ (Seed.copy W 0) Z)
    (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n)) (ch : Chord θ a b w v) :
    ∀ᵐ z ∂ν₀, Chord θ (fun n => (ha n).raw z) (fun n => (hb n).raw z) (h.raw z)
      (h.rawJet v Z z) := by
  have hg : Chord θ (fun n => (a n).2.1.2.1) (fun n => (b n).2.1.2.1)
      w.2.1.2.1 v.2.1.2.1 :=
    ⟨ch.ne,ch.fst.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.snd.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.vel.snd_nhds.fst_nhds.snd_nhds.fst_nhds⟩
  filter_upwards [hc.chord (scale_chord h ha hb ch)] with z hz
  exact weighted hg hz

theorem dry_near (h : s.Room w) {z : ℕ → Ω} (hz : h.Dry z)
    (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hf : Tendsto (fun n => (ha n).raw z) atTop (𝓝 (h.raw z))) :
    ∀ᶠ n in atTop, (ha n).Dry z := by
  have ht' : Tendsto (fun n => B/(ha n).data.i.ε^2) atTop (𝓝 (B/h.data.i.ε^2)) := by
    simp_rw [threshold]
    exact (show Continuous (fun x : Input => B*Real.exp (2*(-x.1))) by fun_prop).continuousAt.tendsto.comp ht
  exact (hf.norm.eventually_lt ht' hz)

theorem initial_chord (h : s.Room w) (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {z : ℕ → Ω} (hz : h.Dry z)
    (hf : Chord θ (fun n => (ha n).raw z) (fun n => (hb n).raw z) (h.raw z)
      (h.rawJet v Z z)) :
    Tendsto (fun n => (θ n)⁻¹ • (s.potentialAt 0 (a n) z-s.potentialAt 0 (b n) z))
      atTop (𝓝 (h.initialJet v Z z)) := by
  have hm : Tendsto (fun n => (θ n)⁻¹ • ((a n).2.1.1 - (b n).2.1.1)) atTop
      (𝓝 v.2.1.1) := ch.vel.snd_nhds.fst_nhds.fst_nhds
  refine ((multiplication.continuous.tendsto _).comp
    ((hm.smul (tendsto_const_nhds (x := (1:Field)))).sub hf.vel)).congr' ?_
  filter_upwards [h.dry_near hz ha ch.fst hf.fst,h.dry_near hz hb ch.snd hf.snd]
    with n h₁ h₂
  rw [Function.comp_apply,(ha n).dry_value h₁,(hb n).dry_value h₂,
    bare,bare,← map_sub,← map_smul,sub_sub_sub_comm,← sub_smul,sub_sub_sub_cancel_right,
    smul_assoc,← smul_sub]

end Room
end Gauge
end Critical.Shield.Method.Vary
