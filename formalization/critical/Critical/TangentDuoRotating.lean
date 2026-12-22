import Critical.TangentDuoSuffixSeal
import Critical.SpatialRestartOrbitMark

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpunFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

theorem spun_rows (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hkin : ‖kinetic (b r)‖ ≤ Meter.radius)
    (hband : N*(b r).2.1^2 ∈ Icc (2:ℝ) 64)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hf : 0 < f)
    (hC₀ : 0 ≤ C₀) (hK₀ : 0 ≤ K₀) (hd₀ : 0 ≤ δ) (hd : δ < 1/200)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (herr : ∃ U₁ U₂, Cubic.Feed.Scalar.RotatingSize N H U₁ U₂ ∧
      d.room.self_of_nhds.RotatingRemainders (arcDirection b r l (σ • L)) L
      (r₀) (-(2*β)*M) N σ U₁ U₂)
    (hend : d.room.self_of_nhds.EndRates (arcDirection b r l (σ • L)) (r₀) N σ K₀) :
    d.ActualRows p (arcDirection b r l (σ • L)) σ C₀ K₀ H := by
  let e := arcDirection b r l (σ • L)
  let h₀ := d.room.self_of_nhds
  have hc := hpay.mono (mul_le_mul_of_nonneg_right t.cost hs.le)
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')
  have hU : 0 ≤ markPrice H := by
    have := zero_lt_one.trans_le hH.1
    unfold Cubic.Feed.Scalar.markPrice Cubic.Feed.Scalar.startPrice
    positivity
  have hky : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      ‖q₀.kineticRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)‖ ≤ 2*σ := by
    intro y q₀ hy₀ hy
    exact (hprob.axis_row (hu:=d.small) d.fit h.back hi hx fr q₀ hy hs hL hmass hsl t.mass t.large
      h.origin h.moving t.wide t.left h.masses hy₀ (by nlinarith only [q.beta,g.pos,hy]) hJ hd t.speed
      h.ordinary t.right hR t.height hc h.reflected hd₀ h.evidence h.fold h.angle t.regular h.turn
      h.law hf).kinetic_small (d.fit.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le (by linarith only [hd₀]))
  obtain ⟨U₁,U₂,hsize,herr⟩ := herr
  have hvy : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      |q₀.varianceRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)/σ| ≤ markPrice H/N :=
    hprob.rotating_marked_until d.fit t.regular d.small hi hx hs hL hmass hsl t.mass t.large
    t.wide h.turn h.law fr hf t.left t.right h.evidence h.moving hR t.height hc h.back h.scalar hkin
    hband hK hH hKH t.scalar t.regularity t.small hsize herr
  obtain ⟨hlz,hlb⟩ := p.full_rows d.fit d.small hK₀ hU hprob hi hx hs t.regular t.wide h.turn h.law
    fr hf hg' hsp t.left h.moving h.back hend hky hvy
  let q₁ := g.strip_shot (show -M ≤ -β*M by
    linarith only [g.pos,mul_le_mul_of_nonneg_right d.small g.pos.le]) le_rfl
  have hmu : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -β*M →
      |q₀.massRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)| ≤ 4*(1+C₀)*σ :=
    hprob.full_mass d.room d.fit t.regular d.small hi hx h.evidence hs h.moving
    t.wide hR t.height hC₀ hpay q₁ h.back fr hg' hsp
  refine ⟨?_,?_,?_,hlz,?_,hlb⟩
  · intro i hi'
    have hz := axis_radius_range d.fit t.first d.small hi'
    simp only [physicalReadings,measurements,min_eq_left hi']
    exact hmu (g.scheduled d.fit d.small hi') hz.1 (hz.2.trans
      (by linarith only [mul_nonneg q.beta.le g.pos.le]))
  · intro i _
    let z := g.flat_shot p.grid i
    change |z.massRow h₀ d.room (s₀) (readingVelocity (s₀) (b r).2.1 e)| ≤ _
    rw [← h₀.signal_row d.room z,h₀.signal_physical d.room z (p.grid.fit.pos (Nat.zero_le _)),
      ← h₀.signal_physical d.room z (d.fit.pos (Nat.zero_le _)),h₀.signal_row d.room z]
    exact hmu z ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _))) (p.grid.interval i).2
  · intro i hi'
    have hz := axis_radius_range d.fit t.first d.small hi'
    simp only [physicalReadings,measurements,min_eq_left hi']
    exact hky (g.scheduled d.fit d.small hi') hz.1 hz.2
  intro i hi'
  have hz := axis_radius_range d.fit t.first d.small hi'
  simp only [physicalReadings,measurements,min_eq_left hi']
  exact hvy (g.scheduled d.fit d.small hi') hz.1 hz.2

end Board
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpunPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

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

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)

private theorem sufficient_spun_log (t : ℝ) (ht : 40000 ≤ t) : 100*Real.log t ≤ t := by
  have hp : 0 < t := by linarith
  have hh : 200 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) hp.le).mpr
    (by linarith only [ht])
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hl
  nlinarith only [hl,hh,Real.sq_sqrt hp.le]

theorem SensorSetup.path_under_spun_centers {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ K₀ ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ K₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        (∃ U₁ U₂, Cubic.Feed.Scalar.RotatingSize N H U₁ U₂ ∧
          d.room.self_of_nhds.RotatingRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a U₁ U₂) ∧
        d.room.self_of_nhds.EndRates e r₀ N a K₀ ∧ (d.ActualRows p e a C₀ K₀ H → d.CenterSteps p e C a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.discrete_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with J hf hJ
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀ hK₀ hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  obtain ⟨T,hT'⟩ := eventually_atTop.1 norm_kinetic_small
  filter_upwards [hf C f d₀ hC hpf hfc hfd,eventually_ge_atTop T,
    pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,both_starts W φ m B J hβ hJ C,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually
      (eventually_ge_atTop (100*C*(4*(1+C₀))))]
    with N hf hN hthr hfirst hm
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have t := hthr _ d.fit.low
  have hkin := hT' A (hN.trans d.fit.low) hx
  have hband := coupling_band d.fit hx
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hq' := (d.room.self_of_nhds.plate_strength (plate_at_base hx) d.fit).2.1
  have hge : d.room.self_of_nhds.data.g = (b r).2.1 :=
    (values d.room.self_of_nhds.pos (b r) d.room.self_of_nhds.inside).2.1
  rw [hge,le_div_iff₀ s.pos] at hq'
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro i hi' z ht _
    have hb := hi.bound i hi' z ht
    linarith only [hb,abs_nonneg (heightAt (s.sample (b r)) P i z)]
  let Q := fun a => d.room.self_of_nhds.PathProbes e r₀ N a f d₀
  have hS : 0 < S := Real.rpow_pos_of_pos (zero_lt_one.trans d.fit.positive) _
  refine Readings.paired_bound (r₁:=d.physicalReadings) (r₂:=p.terminalRows)
    (x₁:=X) (x₂:=Y) (j:=Tangent.Radii.count N A θ) (k:=p.grid.part.count)
    hs hS Q ?_ ?_
  · intro a ha h₁ h₂
    obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hs ha hmass hL hsl
    have ha' := hs.trans_le ha
    have hw := hf d hsig hline (plate_grow hJ hx) t.first hg' hq (L:=(σ/a) • L) (v:=v) ha' hm' hL' hl'
    rw [he] at hw
    exact hw (fun i hi => (h₁ i hi).trans (enlarged_allowance d.fit.positive.le ha'.le))
      hrun p hD₀ (fun i hi => (h₂ i hi).trans (enlarged_allowance d.fit.positive.le ha'.le))
  intro a ha h₃ h₁ h₂
  have ha' := hs.trans ha
  obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hs ha.le hmass hL hsl
  obtain ⟨herr,hend,hstep⟩ := hsteps a ha h₁ h₂ h₃ hL' hm' hl'
  have hk := d.spun_rows p hpath t hi hx fr hkin hband ha' hL' hm' hl' hJ hR hpf
    hC₀ hK₀ hδ₀ hd' hξ hH hξH
  let p₁ := (t.first.geometry d.fit hg' hq).budget t.first.ready
  have hseed := hfirst d p hi hx fr ha' hm' hL' hl' p₁ hC le_rfl
  rw [he] at hk hseed
  have hactual := hk (hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)) h₃ herr hend
  exact (hstep hactual).contract hactual t hC hc₀ hg' hq hq' hm ha'
    hseed.1 hseed.2.1 hseed.2.2.1 hseed.2.2.2

theorem SensorSetup.path_under_spun_fluctuations {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ K₀ ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ K₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        (∃ U₁ U₂, Cubic.Feed.Scalar.RotatingSize N H U₁ U₂ ∧
          d.room.self_of_nhds.RotatingRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a U₁ U₂) ∧
        d.room.self_of_nhds.EndRates e r₀ N a K₀ ∧ (d.ActualRows p e a C₀ K₀ H → d.Fluctuations p e a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_spun_centers hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf] with R hf
  filter_upwards [hf] with J hf
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀ hK₀ hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  have htu : 8*f < 3*β/4 := by linarith only [hfc,hc',q.beta]
  obtain ⟨T,hT'⟩ := eventually_atTop.1
    (warm_switch_laws W φ m B d₀ (by linarith only [hβ] : β ≤ 1)
      family.profiles hpf htu)
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀ hK₀ hξ hH hξH hδ₀ hd',
    eventually_ge_atTop T,pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually
      (eventually_ge_atTop (100*C*(1+2*q.setup.loss.K)))]
    with N hf hN hthr hb
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  refine hf d p hsig hline hD₀ hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hpay ?_
  intro a ha hearly hlate hprob hL' hm' hl'
  obtain ⟨hr,ht,hc⟩ := hsteps a ha hearly hlate hprob hL' hm' hl'
  refine ⟨hr,ht,fun hrow => ?_⟩
  have h₁ := Fluctuations.steps d p hpath (hthr A d.fit.low)
    hi hx fr (hs.trans ha) hL' hm' hl' hC hb (hT' A (hN.trans d.fit.low))
  have he := (enlarged_direction hs ha.le hmass hL hsl).2.2.2
  rw [he] at h₁
  exact h₁ hprob (hc hrow)

theorem SensorSetup.path_under_rotating {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ D ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ D → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (AllModes W φ m B J R N → PairModes W φ m B J R N U → ∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.room.self_of_nhds.TraceBound e r₀ N a (endPrice (traceBudget C₀ R U) 2) →
        (∃ U₁ U₂, Cubic.Feed.Scalar.RotatingSize N H U₁ U₂ ∧
          d.room.self_of_nhds.RotatingRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a U₁ U₂) ∧
        d.room.self_of_nhds.LateResponse e r₀ N a D ∧ (d.ActualRows p e a C₀ (max (traceBudget C₀ R U) D) H → d.Fluctuations p e a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_spun_fluctuations hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,all_modes W φ m hB family hT R,all_pairs W φ m hB family hT R,
    trajectory_angles W φ m hB family hT R,eventually_ge_atTop (0:ℝ)] with J hf hwm hp ha hJ
  obtain ⟨U,hU,hp⟩ := hp
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ D ξ H δ hC₀ hD hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  let K₀ := max (traceBudget C₀ R U) D
  have hK := Cubic.Feed.traceBudget_nonneg hC₀ hR hU
  have hg := (tendsto_pow_atTop (show (20:ℕ) ≠ 0 by decide)).comp Tangent.Origin.grows
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀
      (hD.trans (le_max_right _ _)) hξ hH hξH hδ₀ hd',
      pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,hwm,hp,ha,hg.eventually
      (eventually_ge_atTop (4*C₀)),eventually_ge_atTop (40000:ℝ)]
    with N hf hthr hwm hp hangle hdisc hlog
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  refine hf d p hsig hline hD₀ hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hpay ?_
  intro a ha hearly hlate hprob hL' hm' hl'
  have t := hthr A d.fit.low
  have hband := coupling_band d.fit hx
  have hg₀ := (hpath.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hsp := (jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')).trans
    (mul_le_mul_of_nonneg_left ha.le (Real.exp_pos _).le)
  let q₁ := s.strip_shot (show -A ≤ -β*A by
    linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]) le_rfl
  have ho : OriginAtBase W φ m B J N hβ := hpath.origin
  have hstart := ho.stability hi hx fr d.room.self_of_nhds d.fit hs hL hmass
    hsl hJ hd' t.speed
  have hinit : ‖(s.scheduled d.fit hβ (Nat.zero_le _)).kineticRow
      d.room.self_of_nhds d.room r₀ X‖ ≤ 2*a := by
    have hu : d.room.self_of_nhds.RowBalance (s.scheduled d.fit hβ (Nat.zero_le _)) d.room
        e L σ (N^(-(2*δ))) := ⟨r₀,d.fit.pos (Nat.zero_le _),hstart.trans (by
            have := zero_lt_one.trans d.fit.positive
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))⟩
    exact (hu.kinetic_small (d.fit.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le
        (by linarith only [hδ₀]))).trans (mul_le_mul_of_nonneg_left ha.le zero_le_two)
  obtain ⟨hrate,hbound⟩ := hprob.kinetic_path d.room d.fit t.regular hβ hi hx hpath.evidence
    (hs.trans ha) hpath.moving t.wide hR t.height hC₀
    (hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)) q₁ hpath.back fr hg' hsp t.left
    hwm.2 hangle hU hp hpath.turn hpath.law hpf hpath.fold hdisc
    (sufficient_spun_log N hlog) zero_le_two hinit
  obtain ⟨hr,ht,hc⟩ := hsteps hwm.1 hp a ha hearly hlate hprob hL' hm' hl' hbound
  refine ⟨hr,hrate.combine hK (le_max_left _ _) d.fit hβ t.regular (hs.trans ha).le ?_,hc⟩
  intro j hj y hy hyt
  refine (ht j hj y hy hyt).trans ?_
  unfold Cubic.Feed.endSlope
  have hn := zero_lt_one.trans d.fit.positive
  have hD₁ : D ≤ K₀ := le_max_right _ _
  gcongr

end Board
end Gauge
end Critical.Shield.Method.Vary

end

