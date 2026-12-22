import Critical.TransitArcVisitJoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitProbeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



structure VisitProbe (s : Gauge W φ m B A) where
  y : ℝ
  p : s.Shot y

namespace VisitProbe
variable (d : s.VisitProbe)
def index := s.grid.firstFace d.y
def slope (v : Input) (k : Grid 4) := change (d.p.harmonic k) v
def mixed (v : Input) (x : Input × ℝ) (z : ℕ → Ω) :=
  d.p.harmonicFluctuation x.1 z * d.slope v 0 x z

theorem sample (h : s.Room w) {y : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : d.index = j) (k : Grid 4) (z : ℕ → Ω) :
    d.p.harmonic k w z =
      visitRead k (Lens.triple (h.contact hj hy) z,visitSettings k d.y) := by
  subst j
  rw [d.p.harmonic_eq k h,(Lens.terminal_spec _ z h.near q.short).2]
  rfl

theorem slope_meas (v : Input) (k : Grid 4) (x : Input × ℝ) :
    AEStronglyMeasurable (d.slope v k x) ν₀ :=
  (((d.p.harmonic_meas k (x.1+x.2 • v)).sub (d.p.harmonic_meas k x.1)).div_const _).aestronglyMeasurable

theorem mixed_meas (v : Input) (x : Input × ℝ) :
    AEStronglyMeasurable (d.mixed v x) ν₀ :=
  (d.p.harmonicFluctuation_meas x.1).aestronglyMeasurable.mul (d.slope_meas v 0 x)

variable {l : ℕ → s.VisitProbe}

def prediction (y : ℝ) (k : Grid 4) (p v : Lens.Triple) :=
  fderiv ℝ (visitRead k) (p,visitSettings k y) (v,0)

theorem slope_limit (ht₀ : Tendsto (fun n => (l n).y) atTop (𝓝 y))
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : ∀ n, (l n).index = j)
    {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → Operator}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hd : s.Differential j w v E D) (k : Grid 4)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict E,
      Tendsto (fun n => (l n).slope v k (a n) z) atTop
        (𝓝 (prediction y k (Lens.triple (hw.self_of_nhds.contact hj hy) z)
          (hw.self_of_nhds.trend (-y) v (D z)))) := by
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hm : Tendsto (fun n => (a n).1+(a n).2 • v) atTop (𝓝 w) := (offsets_move v).comp ha
  have ht : Tendsto (fun n => (a n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (ha.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, (a n).2 ≠ 0 := ha.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hm.eventually hw).and (hb.eventually hw))
  let shift (n : ℕ) := n+N
  have hl : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  let b (n : ℕ) := (a (shift n)).1
  let θ (n : ℕ) := (a (shift n)).2
  have hx (n : ℕ) : s.Room (b n+θ n • v) := (hN (shift n) (Nat.le_add_left _ _)).1
  have hy₀ := hy
  have hy (n : ℕ) : s.Room (b n) := (hN (shift n) (Nat.le_add_left _ _)).2
  have ch : Chord θ (fun n => b n+θ n • v) b w v :=
    Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  filter_upwards [hd a ha,ae_restrict_of_ae (continuous_seq hj hw hb),
    ae_restrict_of_ae (continuous_seq hj hw hm)] with z hz h₁ h₂
  have he := triple_chord hw.self_of_nhds hj hy₀ z hx hy ch (D := D z)
    ⟨ch.ne,h₂.comp hl,h₁.comp hl,hz.comp hl⟩
  have hs : ContDiffAt ℝ 1 (visitRead k) (Lens.triple
      (hw.self_of_nhds.contact hj hy₀) z,visitSettings k y) := by
    simpa only [show -(hw.self_of_nhds.contact hj hy₀).s = y from neg_neg y] using
      visit_smooth (hw.self_of_nhds.contact hj hy₀) z hw.self_of_nhds.near q.short k
  have hc := (visit_chord he (ht₀.comp hl) hs).vel
  apply (tendsto_add_atTop_iff_nat N).mp
  apply hc.congr
  intro n
  let d := l (shift n)
  change _ = (d.p.harmonic k (b n+θ n • v) z - d.p.harmonic k (b n) z) / θ n
  rw [d.sample (hx n) hj hy₀ (hi _),d.sample (hy n) hj hy₀ (hi _),div_eq_inv_mul]
  rfl

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
