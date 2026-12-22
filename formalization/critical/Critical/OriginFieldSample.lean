import Critical.OriginNoiseReal
import Critical.OriginMatrixReal
import Critical.OriginSampled

/-! Initial readings on the physical lattice. Both scalar columns and
the entire matrix column are supplied by the preceding estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originFieldSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def FieldSafe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → Fit N A θ →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) ∧ (ν₀).real (h.safe j)ᶜ ≤ 1/100

def FirstThree (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (p : Fit N A θ), w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ 1/100 →
    ∀ e : Bounds, let T := s.measurements p hu hw e
                  ‖T.z 0 (0,1,0,0)‖ ≤ 1/50 ∧
                  ‖T.z 0 (0,0,w.2.1.2.1,0)‖ ≤ 1/50 ∧
                  ∀ u, ‖T.z 0 (0,0,0,u)-u‖ ≤ 1/50*‖u‖

theorem first_three (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, FirstThree W φ m B J N hu := by
  filter_upwards [mass_column W φ m B J q.beta hu,noise_column W φ m B J q.beta hu,
    matrix_column W φ m B J q.beta hu] with N h₁ h₂ h₃
  intro A θ s w hw p hp hq j h ha hs e
  exact ⟨h₁ s hw p hp hq ha e,h₂ s hw p hp hq ha e,h₃ s hw p hp hq ha hs e⟩

variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)

def FieldInputs (C a b : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let g := w.2.1.2.1
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  Partials (T.m 0) (T.b 0) C g (1/20) ∧
  Columns (e.D 0) a b g (C*M) C ∧
  InitialCost (e.F 0) ∧
  ShortTests (s.initialSpectrum p hu hw (1,a,b,0) - initialMode φ w N A θ b)
    (α*g*M/2 - e.F 0 (1,a,b,0)) ∧
  e.F 0 (0,1,0,0) ≤ 3/100 ∧ e.F 0 (0,0,g,0) ≤ 3/100 ∧
  (∀ u, e.F 0 (0,0,0,u) ≤ 3/100*‖u‖) ∧
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

theorem initial_of_field (h : Regime C N θ) (hp : w ∈ Plate β J A)
    (hv : ModeWindow φ C N) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (hsafe : FieldSafe W φ m B J R N)
    (hh : FirstThree W φ m B J N hu)
    (ht : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hi : s.FieldInputs p hu hw e C a b) :
    let T := s.measurements p hu hw e
    let z := h.geometry p hg hq
    T.Initial (z.budget h.ready) z.size a b := by
  obtain ⟨hs,hd,hf,hℓ,h₁,h₂,h₃,hc⟩ := hi
  have hn := zero_lt_one.trans p.positive
  have hy := (Plate.modes hp hv p hg hq hb).2.1
  have hm : 0 ≤ w.2.1.2.1*N^(-1/50:ℝ) := by positivity
  have he : N^(1/2000:ℝ)/2*w.2.1.2.1^2*N^(-1/50:ℝ) =
      N^(1/2000:ℝ)*w.2.1.2.1*(w.2.1.2.1*N^(-1/50:ℝ))/2 := by ring
  rw [he] at hy
  refine initial_of_columns hm hs hd ?_ hc
  obtain ⟨ha,hv'⟩ := hsafe s hw hp ht p
  obtain ⟨h₀,h₀',h₀''⟩ := hh s hw p hp hq ha hv' e
  let T := s.measurements p hu hw e
  refine ⟨mean_cost hf,?_,?_,?_,?_⟩
  · have hl := hℓ.project
    rw [map_sub] at hl
    change ‖T.z 0 (1,a,b,0)-0‖ + e.F 0 (1,a,b,0) ≤
      N^(1/2000:ℝ)*w.2.1.2.1*(w.2.1.2.1*N^(-1/50:ℝ))
    unfold T
    rw [sub_zero,s.measure_matrix p hu hw e (Nat.zero_le _)]
    change ‖Match.project (s.initialSpectrum p hu hw (1,a,b,0))‖ + _ ≤ _
    have hz := norm_sub_norm_le (Match.project (s.initialSpectrum p hu hw (1,a,b,0)))
      (Match.project (initialMode φ w N A θ b))
    linarith only [hz,hl,hy.project]
  · change ‖T.z 0 (0,1,0,0)-0‖ + e.F 0 (0,1,0,0) ≤ 1/20
    rw [sub_zero]
    exact (add_le_add h₀ h₁).trans_eq (by norm_num)
  · change ‖T.z 0 (0,0,w.2.1.2.1,0)-0‖ + e.F 0 (0,0,w.2.1.2.1,0) ≤ 1/20
    rw [sub_zero]
    exact (add_le_add h₀' h₂).trans_eq (by norm_num)
  · intro u
    change ‖T.z 0 (0,0,0,u)-u‖ + e.F 0 (0,0,0,u) ≤ 1/20*‖u‖
    exact (add_le_add (h₀'' u) (h₃ u)).trans_eq (by ring)

end Gauge

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def FieldSampled (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    s.SampleInputs p hu hw e C ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      s.FieldInputs p hu hw e C a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)

theorem field_sampled (hp : w ∈ Gauge.Plate β J A) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy : Gauge.ModeWindow φ C N)
    (hsafe : Gauge.FieldSafe W φ m B J R N)
    (hh : Gauge.FirstThree W φ m B J N hu)
    (htp : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (ht : FieldSampled h p hu w hg hq s hw n r R) :
    Expanded h p hu w hg hq s hw n r R := by
  obtain ⟨e,hl,hb⟩ := ht
  have he := s.sample_remainders p hu hw e hp hx hv hg hq hl
  refine ⟨e,he,?_⟩
  intro a b hm ha
  obtain ⟨h₁,h₂⟩ := s.matched_mass p hu hw e hp hy hv hg hq he ha hm.slope hm.mass
  obtain ⟨hi,hj⟩ := hb a b hm ha h₁ h₂
  exact ⟨s.initial_of_field p hu hw e h hp hy hg hq hm.slope hsafe hh htp hi,hj⟩

end Shooting

structure FieldSampledTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) (hu : β ≤ 1/100000000) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.FieldSampled h p hu w hg hq s hw n r R


theorem FieldSampledTests.expanded {hu : β ≤ 1/100000000}
    (ht : FieldSampledTests W φ m B J R N C θ r hu) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy' : Gauge.ModeWindow φ C N)
    (hsafe : Gauge.FieldSafe W φ m B J R N)
    (hh' : Gauge.FirstThree W φ m B J N hu) :
    ExpandedTests W φ m B J R N C θ r hu := by
  refine ⟨ht.outside,?_⟩
  intro n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq
  exact Shooting.field_sampled h p hu w hg hq s hr hh hv hx hy' hsafe hh' hy
    (ht.inside n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq)

theorem FieldSampledTests.eventually_expanded {hu : β ≤ 1/100000000}
    (ht : ∀ᶠ N in atTop, FieldSampledTests W φ m B J R N C θ r hu)
    (hc : 0 ≤ C) (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.FieldSafe W φ m B J R N) :
    ∀ᶠ N in atTop, ExpandedTests W φ m B J R N C θ r hu := by
  filter_upwards [ht,hv,Gauge.base_window φ β J,Gauge.mode_window φ hc,hs,
    Gauge.first_three W φ m B J hu] with N h h₀ h₁ h₂ h₃ h₄
  exact h.expanded h₀ h₁ h₂ h₃ h₄

end Critical.Shield.Method.Vary


