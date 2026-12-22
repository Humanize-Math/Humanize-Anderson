import Critical.StripSound
import Critical.RollingReset
import Critical.StripFollowing
import Critical.StripStage

/-! Uniform control on any two admissible readings of the same radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

structure CheckAt (s : Gauge W φ m B L) (x : State) (J R y : ℝ) (i : ℕ) : Prop where
  valid : Trajectory.Body.Safe β J L x
  cap : Through (s.sample x) P y R
  face : Face (s.sample x) y i

structure Gain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A N : ℝ) (r : Rules) : Prop where
  inward : ∀ {M : ℝ} (s : Gauge W φ m B M) {x : State}, N ≤ M →
    Trajectory.Body.Safe β J M x → Inward (s.sample x) P R A
  reset : ∀ {L M : ℝ} {s : Gauge W φ m B L} {v : Gauge W φ m B M}
    {x z : State} {y u μ : ℝ} {i l j n : ℕ},
    N ≤ M → M ≤ L → L ≤ 2*N → CheckAt s x J R y i → CheckAt v z J R y j →
    Face (s.sample x) y l → |s.read x l y - μ| ≤ r.K*Real.exp (-r.c*N) →
    (n:ℝ) ≤ r.K*N^5 →
    (∃ h : Cap.HeldMean L M μ (v.read z j y),
      h.k ≤ n ∧ h.V = r.K*Real.exp (-r.c*N) ∧ h.J = r.K*Real.exp (-r.c*N)) →
    u = heightAt (s.sample x) P i y/(s.sample x).i.variance →
    ∃ d : Cap.Hold R u (heightAt (v.sample z) P j y) (v.sample z).i.variance,
      d.a₁ = heightAt (v.sample z) P j y

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem gains (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ r : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R ((rateAt l).height φ β J) N r := by
  filter_upwards [all_sound W φ m d hh hb hδ hu hT] with l hl
  filter_upwards [hl,eventually_ge_atTop (240:ℝ)] with R hr hp
  filter_upwards [hr] with J hJ
  intro r
  have hk : 0 < r.K := by linarith only [r.size]
  filter_upwards [hJ,Gauge.reset_faces W φ q m d.moving (rateAt l) hp hk r.rate] with N h h'
  refine ⟨fun {M} s {x} hm hx => (h M hm s hx).inward,?_⟩
  intro L M s v x z y u μ i l j n hn hm hl h₀ h₁ hface hread hc hv he
  have hh₀ := (h L (hn.trans hm) s h₀.valid).inward
  have hs := hh₀.reliable.shift h₀.cap (by linarith only [hp]) hh₀.gap h₀.face hface
  exact h' s v hn hm hl h₀.valid h₁.valid hface h₁.face
    ((h L (hn.trans hm) s h₀.valid).orders h₀.cap hface)
    ((h M hn v h₁.valid).orders h₁.cap h₁.face) hread hs hc hv he

end Critical.Shield.Method.Vary
