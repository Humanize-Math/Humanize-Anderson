import Critical.ScoreBoundary
import Critical.MeterFocus
import Critical.SpatialKernelGauge

/-! Probability estimates are uniform along the whole parameter cell.
The remaining local measurements concern only the signed observable. -/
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

open Trajectory (Rules velocities direction activeStrip stateBox)
open Trajectory.Chart (moveCost)
open Alarm.Selection
variable {C : ℝ} {r : Rules}

namespace Gauge

theorem covered (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hc : OffBall.Clipping W φ 64 B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hp : Screens W φ m 2 B (crudePrice m + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Covered W φ m B J R N := by
  obtain ⟨l,he,hi⟩ := ((Spatial.all_scarce W φ m 2 (by norm_num) d hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  obtain ⟨U,hU⟩ := eventually_atTop.mp hg
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hi,eventually_ge_atTop (40:ℝ),ht.eventually (cores d hh hb hδ hu hT hp)]
    with R hR hr hd
  filter_upwards [hR,Vary.large_height φ (rateAt l) q.beta (2*R),hd,eventually_gt_atTop (0:ℝ)]
    with J hJ ha hD hj
  have hs := (he J).scarce
  have hn := Reset.incoming (rateAt l) (by linarith only [hr] : 0 < R)
    (by linarith only [ha,hr]) hg (by
      filter_upwards [hJ] with M hm
      intro s x hx
      exact (hm _ (s.at_length x) (s.valid hx)).reliable) hs.physical hs.fixed
  filter_upwards [hn,hD,eventually_ge_atTop U,eventually_gt_atTop (64*J)] with N h h' he hf
  exact ⟨h',fun M hM => hU M (he.trans hM),h,hr,hj,hf⟩

theorem Covered.near (h : Covered W φ m B J R N) {n : ℕ}
    (hs : Gauge W φ m B (max N (n:ℝ))) (hn : ⌊max N (n:ℝ)⌋₊ = n)
    (hw : ∀ᶠ u in 𝓝 w, hs.Room u) :
    ∀ᶠ u in 𝓝[stateBox n] w, ∀ L, Site W φ m B J R N L n u →
      hs.Shot (-β*L) → ∀ g : hs.Room w, g.Exclusion (hs.grid.firstFace (-β*L)) (crudePrice m) := by
  let S (u : Input) (k : ℕ) :=
    ∃ L, Site W φ m B J R N L n u ∧ hs.Shot (-β*L) ∧ k = hs.grid.firstFace (-β*L)
  have he : ∀ᶠ u in 𝓝 w, ∀ k ≤ hs.grid.k, S u k → ∃ g : hs.Room u, g.Exclusion k (crudePrice m) := by
    filter_upwards [eventually_eventually_nhds.mpr hw] with u hu k _ hk
    obtain ⟨L,hL,p,rfl⟩ := hk
    exact ⟨hu.self_of_nhds,h.strict (le_max_left _ _) hn rfl hu hu.self_of_nhds hL p⟩
  filter_upwards [(hw.self_of_nhds.excluded_near S he).filter_mono nhdsWithin_le_nhds]
    with u hu L hL p g
  exact hu _ p.bound ⟨L,hL,p,rfl⟩

end Gauge

def Pivot.Probe (a : Pivot C N) (ρ : State) (w : Input) (p : s.Shot y) : Prop :=
  ∀ h : s.Room w, ∃ (U : (ℕ → Ω) → UnitTorusOperator) (i : ℕ) (u : ℝ),
    p.Annular w U ∧ p.Points h (direction (a.move ρ)) U (u*(a.series ρ).D i) ∧
      a.Read A y i u

def Probed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    (∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧ (N < (n:ℝ)+1 → ∀ L, ¬Site W φ m B J R N L n u)) ∨
    (∃ (s : Gauge W φ m B (max N (n:ℝ))) (a : Pivot C N),
      ⌊max N (n:ℝ)⌋₊ = n ∧ max N (n:ℝ) ≤ -w.1 ∧ (∀ᶠ z in 𝓝 w, s.Room z) ∧
      ∀ ρ : State, a.hit ρ → ∀ᶠ u in 𝓝[stateBox n] w,
        a.move ρ ∈ (r.tests N n).good u ∧
        ∀ L, Site W φ m B J R N L n u → ∀ p : s.Shot (-β*L), a.Probe ρ w p)

theorem Probed.focused (h : Probed W φ m B J R N C r) (hc : Gauge.Covered W φ m B J R N) :
    Focused W φ m B J R N C r := by
  intro n hn w hw
  rcases h n hn w hw with ho|⟨s,a,he,hs,hb,hr⟩
  · exact Or.inl ho
  refine Or.inr ⟨s,a,he,hs,hb,fun ρ hρ => ?_⟩
  filter_upwards [hr ρ hρ,hc.near s he hb] with u hu hz
  exact ⟨hu.1,fun L hL p g => ⟨hz L hL p g,hu.2 L hL p g⟩⟩

end Critical.Shield.Method.Vary
