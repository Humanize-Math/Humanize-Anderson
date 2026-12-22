import PaperAlignment.ShapeDriftPast
import PaperAlignment.ShapeDriftControl
import PaperAlignment.ShapeSolveAgenda
import Critical.AnnulusFrozenSurvey
import Critical.TransitCloudClosed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDCloud : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}
open TwoLoop.Return.FinitePart (segment)
open Alarm.OffBall.Source
variable [StandardBorelSpace Ω] [Nonempty Ω]

open VaryMatrix Tangent
namespace Board
theorem segment_tests_cloud (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {H Q : ℝ} (hc : SegmentClipping W φ ψ H B) (hQ : 0 ≤ Q) (hH : Q+10 ≤ H)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∃ κ > 0, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    ∀ {s : Gauge W (segment φ ψ tₛ htₛ) m B A} {w : Input}, ∀ g : s.Room w,
    -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) (2*R) →
    ∀ {k}, k ≤ s.grid.k → s.grid.logPoint k ≤ -A/100 →
    LockedTests W (segment φ ψ tₛ htₛ) (s.lockedSample w.2.1) k κ H ∧
    (ν₀).real (g.frozenCloud k n f) ≤ Real.exp (-Q*A) := by
  filter_upwards [segment_locked_tests W φ ψ m hb hf hc (by linarith only [hQ,hH]) hT hh hδ hu] with R hr
  intro J
  obtain ⟨κ,hκ,h⟩ := hr J
  obtain ⟨n,hn,hs⟩ := m.segment_locked_past W φ ψ hf.profiles (by norm_num : (0:ℝ) ≤ 2+1)
    hb hQ (half_pos hκ)
  refine ⟨κ,hκ,n,hn,fun f => ?_⟩
  filter_upwards [h,hs f] with A ha h₂ tₛ htₛ s w g hw hx hv k hk hy
  have ht := ha htₛ g hw hx hv hk hy
  refine ⟨ht,?_⟩
  let p := record s.pos w.2.1
  let hG := matrixCube_of_upper p.symm p.cube
  let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let r := s.mesh w.2.1
  let hr := (s.start w.2.1).good.2.1.1
  have hk' : k ≤ (s.lockedSample w.2.1).r.k :=
    hk.trans_eq (s.mesh_eq w.2.1).1.symm
  have he' := h₂ htₛ (c := p.c) (x := Z) hG hr r (s.start w.2.1)
    (point_mass p.size.length p.mass) (principal s.pos w.2.1 hx s.large)
    (s.locked_regular_sample hx) ht.trusted
    (ht.price hκ le_rfl hk' hH)
  exact frozen_past_law (n := (⌊p.i.length⌋₊:ℝ)) s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) (record_length s.pos w.2.1))
    g hw r (s.mesh_eq w.2.1).2 (s.mesh_eq w.2.1).1 k n f (Real.exp (-Q*A)) he'

theorem shape_cloud (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {H : ℝ} (hc : SegmentClipping W φ ψ (H+10) B) (hH : 0 ≤ H)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State} {τ M : ℝ}
      (d : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {k} (_hk : k ≤ Tangent.Radii.count A A τ),
      (ν₀).real (d.room.self_of_nhds.cloud (level (F.pinned r₀) A τ k) n f) ≤ Real.exp (-H*A) := by
  filter_upwards [segment_tests_cloud W φ ψ m hb hf hc hH le_rfl hT hh hδ hu] with R hr
  intro J
  obtain ⟨κ,hκ,n,hn,h⟩ := hr (2*J)
  refine ⟨n,hn,fun f => ?_⟩
  filter_upwards [h f] with A hA F rₛ x τ M d hx hv k hk
  let s := F.pinned rₛ
  let g := d.room.self_of_nhds
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hx.2.2
  have ht := hA rₛ.property g (by exact neg_neg A) hg hv (d.level_open hk).le
    ((s.scheduled d.fit d.small hk).arc.1.trans (d.radius_upper hk))
  refine (measureReal_mono ?_).trans ht.2
  intro z hz hprev
  apply hz
  intro j hj hj' y
  obtain ⟨t,ht',hy⟩ := hprev j hj hj' y
  refine ⟨t,ht',fun l hl hc y hdy hnc => hy l hl hc y hdy ?_⟩
  change g.frozenMask l z y ≠ 0
  rw [←g.mask_sensor (hl.trans hj') z]
  exact hnc

end Board
end Gauge
end Critical.Shield.Method.Vary
end
