import Critical.SpatialKernelClean
import Critical.SpatialKernelEquation

/-! Selection from a failed kernel estimate and passage to the
zero-profile weak equation. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}

def FlatLimit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {z : ℕ → Space Ω} (r : Series v z) : Prop :=
  ∀ (f : EuclideanRealL2) (k : RareWeakPDETest),
    ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ +
      ⟪k.asLp,rareEuclideanCorrection zero_lt_one (r.R 0 f)⟫_ℝ = ⟪k.asLp,f⟫_ℝ

def Counterexample (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B D d : ℝ) :=
  ∃ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (z : ℕ → Space Ω) (r : Series v z) (ρ : ℕ → ℝ),
    Sparse Wn v z ∧ Matrices v ∧ Tendsto (fun n => (v n).j) atTop atTop ∧
    FlatLimit r ∧ ∀ n, 0 < ρ n ∧ ρ n ≤ (v n).radius ∧ (v n).radius ≤ 2*ρ n ∧
      z n ∈ falsePeaks v ρ D d n

theorem RunPeaks.counterexample (p : RunPeaks Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks Wn φ (v n).p (v n).j κ)
    (a : Reference v) (hc : Clipping Wn φ 64 B) (hp : m.Profiles)
    (s : Alarm.Schedule v) {X : ℕ → Space Ω → ℕ → ℝ}
    (hx : Exterior (supply P) (length v) 64 U X)
    (hd : Changes v (ticket 64) s.a s.pos X) : Counterexample Wn φ m L B D d := by
  obtain ⟨cf,hcf⟩ := hd.faults
  obtain ⟨t,z,halong,hfocus,hsilent,hflash⟩ := p.clean hk hq a hc hp hx s.target (cheap_ticket cf)
  have he (n) := (p.valid n).observed.1.origin
  obtain ⟨g,hg,⟨r⟩⟩ := select_series (b := v ∘ t) (fun n => he (t n)) z
  let f := t ∘ g
  have hf : StrictMono f := halong.mono.comp hg
  have ha := sub_along halong hg
  have hsp := (hfocus.sub hg).sparse p.sizes hf
  have hm := a.matrices.sub hf
  have ht := p.deep.comp hf.tendsto_atTop
  have ho n := he (f n)
  have hp := Series.weighted_moved ho ht hm hsp s.pos s.small
    (hcf f (z ∘ g) hf ha.avoid r) (s.matching ha r)
  refine ⟨v ∘ f,z ∘ g,r,ρ ∘ f,hsp,hm,ht,?_,?_⟩
  · intro l k
    exact (hsilent.sub hg).equation ho hsp ht hm (hp 0 l) k
  intro n
  exact ⟨(p.valid (f n)).positive,(p.valid (f n)).lower,(p.valid (f n)).upper,hflash (g n)⟩
end Critical.Shield.Spatial
