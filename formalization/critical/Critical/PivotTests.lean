import Critical.PivotBefore

/-! Local choice at one physical parameter. The common direction
is tested on the centered mesh, with a bound on the prefix there.
The neighborhood of admissible shots is recovered by continuity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}


open Trajectory.Chart (moveCost)

def ActiveCenter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) (w : Input) : Prop :=
  N < (n:ℝ)+1 ∧ NearSite W φ m B J R N n w

def CenterTest (s : Gauge W φ m B A) (w : Input) (n : ℕ)
    (N C R : ℝ) (r : Rules) : Prop :=
  ∃ a : Pivot C N, ∀ ρ, a.hit ρ →
    (∀ᶠ u in 𝓝[stateBox n] w, a.move ρ ∈ (r.tests N n).good u) ∧
    ∀ L ∈ Icc A (2*N), ∀ p : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
      (∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (Gauge.crudePrice m)) →
      a.Probe ρ w p

structure CenterTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) (r : Rules) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ s : Gauge W φ m B (max N (n:ℝ)), ⌊max N (n:ℝ)⌋₊ = n →
      w ∈ Gauge.Plate β J (max N (n:ℝ)) → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      (∀ᶠ u in 𝓝 w, s.Room u) → CenterTest s w n N C R r

theorem CenterTests.focused (h : CenterTests W φ m B J R N C r)
    (hc : Gauge.Covered W φ m B J R N) (hn : 0 < N)
    (hr : ∀ {n : ℕ} {w : Input}, NearSite W φ m B J R N n w →
      ∀ s : Gauge W φ m B (max N (n:ℝ)), ∀ᶠ u in 𝓝 w, s.Room u) :
    Focused W φ m B J R N C r := by
  refine Probed.focused ?_ hc
  intro n ha w hw
  by_cases h₀ : ActiveCenter W φ m B J R N n w
  · have hs := h₀.2
    have hf := (hs.floor_eq hn).resolve_right (ne_of_lt h₀.1)
    have hu : -w.1 ≤ 2*N := hs.limit (f := fun u => -u.1) (g := fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun ht => ht.top.trans ht.short)
    have hd : dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 :=
      hs.limit (f := fun u => dist (kinetic u.2.1) (kinetic u.2.2))
        (g := fun _ => (1/(n:ℝ)^4)/2) (by fun_prop) continuousAt_const (fun ht => ht.close)
    obtain ⟨s⟩ := hc.grids _ (le_max_left N (n:ℝ))
    have hh := hr hs s
    obtain ⟨a,ht⟩ := h.inside n ha w hw h₀ s hf (hs.plate hc.positive hn) hu hd hh
    refine Or.inr ⟨s,a,hf,hs.bottom,hh,?_⟩
    intro ρ he
    obtain ⟨hm,hp⟩ := ht ρ he
    filter_upwards [hm,hc.near s hf hh,
      (s.before_center hc hn hf rfl hs).filter_mono nhdsWithin_le_nhds] with u hu' hx hb
    refine ⟨hu',fun L hL p => hp L ⟨?_,hL.short⟩ p (hb L hL) (hx L hL p)⟩
    exact (hL.plate hc.positive).1.trans hL.top
  obtain ⟨d,hd,hg⟩ := h.outside n ha w hw h₀
  refine Or.inl ⟨d,hd,?_⟩
  by_cases hx : N < (n:ℝ)+1
  · have h' : ¬NearSite W φ m B J R N n w := fun hz => h₀ ⟨hx,hz⟩
    have hh := not_frequently.mp h'
    filter_upwards [hg,hh] with u hu hv
    exact ⟨hu,fun _ L hL => hv ⟨L,hL⟩⟩
  exact hg.mono fun _ hu => ⟨hu,fun h => (hx h).elim⟩

end Critical.Shield.Method.Vary
