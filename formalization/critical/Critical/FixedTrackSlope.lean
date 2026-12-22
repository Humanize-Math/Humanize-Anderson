import Critical.FixedTrackChord
import Critical.FixedTrackTransfer
import Critical.TransitFreezeRegular

/-! All tests on a fixed mesh. The limiting scale can be a boundary of
its interval, so the limiting contact is taken on the selected stage. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 290000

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


structure ProbeAt (s : Gauge W φ m B A) (N : ℝ) where
  Z : ℝ
  window : N ∈ Icc Z (2*Z)
  p : s.Shot (-Critical.Budget.a*Z)
  f : Fourier → ℝ
  smooth : Controlled Z f

namespace ProbeAt

variable (d : s.ProbeAt N)
def index := s.grid.firstFace (-Critical.Budget.a*d.Z)
def probe := d.p.stillObserved (Lens.dampRate d.Z) d.f
def slope (v : Input) := change d.probe v

theorem sample (h : s.Room w) {y : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : d.index = j) (z : ℕ → Ω) :
    d.probe w z = d.f (Lens.FixedTrack.read (Lens.triple (h.contact hj hy) z,settings d.Z)) := by
  subst j
  rw [probe,d.p.pinned_eq (σ:=Lens.dampRate d.Z) (f:=d.f) (Real.exp_pos _) h]
  rfl

theorem measurable (v : Input) (x : Input × ℝ) :
    AEStronglyMeasurable (d.slope v x) ν₀ :=
  (((d.p.integrable_still _ d.smooth (x.1+x.2 • v)).sub
    (d.p.integrable_still _ d.smooth x.1)).div_const _).aestronglyMeasurable

variable {l : ℕ → s.ProbeAt N}

theorem pointwise (ht₀ : Tendsto (fun n => (l n).Z) atTop (𝓝 Z))
    (hj : j ≤ s.grid.k) (hy : -Critical.Budget.a*Z ∈ s.grid.arc j)
    (hi : ∀ n, (l n).index = j)
    {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → Operator}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hd : s.Differential j w v E D)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict E,
      Tendsto (fun n => (l n).slope v (a n) z -
        predicted Z (Lens.triple (hw.self_of_nhds.contact hj hy) z)
          (hw.self_of_nhds.trend (-(-Critical.Budget.a*Z)) v (D z)) (l n).f) atTop (𝓝 0) := by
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
  have hs : ContDiffAt ℝ 1 Lens.FixedTrack.read (Lens.triple (hw.self_of_nhds.contact hj hy₀) z,settings Z) :=
    Lens.FixedTrack.smooth (σ:=Lens.dampRate Z) (hw.self_of_nhds.contact hj hy₀) z hw.self_of_nhds.near q.short (Real.exp_pos _)
  have hc := moving_test (f:=fun n => (l (shift n)).f) he (ht₀.comp hl) (fun n => (l (shift n)).smooth) hs
  apply (tendsto_add_atTop_iff_nat N).mp
  apply hc.congr
  intro n
  let d := l (shift n)
  change _ = (d.probe (b n+θ n • v) z - d.probe (b n) z) / θ n - _
  rw [d.sample (hx n) hj hy₀ (hi _),d.sample (hy n) hj hy₀ (hi _)]
  rfl

end ProbeAt
end Gauge
end Critical.Shield.Method.Vary
