import PaperAlignment.ShapeChordGrowth
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {p : s.Shot y} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (s.grid.firstFace y)
local notation "Op" => UnitTorusOperator


open Outer.Residual
theorem shape_gain_allowance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), Fit N A θ →
    ∀ j < s.grid.k, s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    (1+chordGain m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+chordGain m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro φ A θ s p j hj ht
  have hm := chordGain_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Tangent.Radii.radius N A θ 0 ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (radius_ratio s p)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.low))
open Shield.Alarm.OffBall.Collar


local notation "X₀" => allowance β A
local notation "k₀" => s.grid.firstFace y

structure ChordZone (p : s.Shot y) (h : s.Room w) (σ : ℝ) : Prop where
  speed : (1+chordGain m)^(s.grid.firstFace y) ≤ X₀
  support : ∀ (v : Input) (D : (ℕ → Ω) → Op),
    Remote (ν₁) (h.chordEarlier (s.grid.firstFace y) v D) 256 ((X₀⁻¹)^3) (A^2*σ)

theorem chord_zone (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ),
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → r.ChordZone h σ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (zone_count q.beta q.setup.loss.K)
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (startFactor B),shape_gain_allowance W m B] with N hn hl hh hg
  intro φ A θ s w h p r σ j ha
  have hp := s.pos
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  let b := h.contact r.bound r.arc
  have ht : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  have ht₀ : s.grid.t j ≤ σ^2 := (s.grid.onArc r.bound r.arc).before.trans_eq ht
  have ht₁ := Real.sqrt_le_iff.mpr ⟨hs.le,ht₀⟩
  have hA := radius_cover s p (hl.trans p.low) (hh.trans p.low)
  have hq := hU A (hn.trans p.low) ((Nat.cast_le.mpr hi.le).trans s.grid.count)
  refine ⟨hg s p j hi ht₀,?_⟩
  intro v D x
  obtain ⟨Z,hZ,hz,he⟩ := h.sparse_chord v D hi.le ha (Real.exp_pos _).le
    (by positivity : 0 < A^4) hA ht₁ x
  exact ⟨Z,hZ,hz.trans hq,he⟩

end Critical.Shield.Method.Vary.Gauge.Shot
end