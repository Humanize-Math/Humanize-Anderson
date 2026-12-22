import Critical.TangentDuoTaylorInterval

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTaylorJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


/-- Only the centered measurements on the two grids at strictly positive
indices. The zeroth column comes directly from the initial field. -/
structure Fluctuations (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (σ : ℝ) : Prop where
  old : let X := readingVelocity (r₀) x.2.1 e
        ∀ i, ∀ h : i+1 ≤ (endIndex), ∀ z, eLpNorm (d.residue h X z) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (N^(1/50:ℝ)*σ/4)
  recent : let Y := readingVelocity (s₀) x.2.1 e
           ∀ i < p.grid.part.count, ∀ z, eLpNorm (p.terminalCentered (i+1) Y z) 128
             ((law₀).restrict (d.room.self_of_nhds.safe (g.grid.firstFace (p.grid.atTime (i+1))))) ≤
             ENNReal.ofReal (N^(1/50:ℝ)*σ/4)

theorem Fluctuations.steps (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hc : 1 ≤ C)
    (he : 100*C*(1+2*q.setup.loss.K) ≤ N^(1/50:ℝ))
    (hl : WarmSwitchLaw W φ m B f d₀ M)
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (hf : d.Fluctuations p (arcDirection b r l (σ • L)) σ) :
    d.CenterSteps p (arcDirection b r l (σ • L)) C σ := by
  have hband := coupling_band d.fit hx
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')

  have he'₁ : (1+2*q.setup.loss.K)*σ ≤ N^(1/50:ℝ)*σ/(100*C) :=
    (le_div_iff₀ (by linarith only [hc] : 0 < 100*C)).mpr
      (by linarith only [mul_le_mul_of_nonneg_right he hs.le])
  refine ⟨hf.old,hf.recent,?_,?_⟩
  · intro X i hi'
    have hc₁ := (axis_radius_range d.fit t.first d.small (Nat.le_of_lt hi')).1
    have hc₂ := (axis_radius_range d.fit t.first d.small (show i+1 ≤ (endIndex) from hi')).2
    have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
      hl hg' hsp (d.fit.pos (Nat.zero_le _)) (g.scheduled d.fit d.small (Nat.le_of_lt hi'))
      (g.scheduled d.fit d.small hi') hc₁ (d.ordered hi')
      (hc₂.trans (by linarith only [mul_nonneg q.beta.le g.pos.le]))
    dsimp only at h₁
    rw [d.slot_valid _ hi'] at h₁
    simp only [difference,meanField,min_eq_left (show i+1 ≤ (endIndex) from hi'),
      min_eq_left (Nat.le_of_lt hi')]
    exact h₁.weaken (mul_le_mul_of_nonneg_left he'₁ (sq_nonneg _))
  intro Y i _
  have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
    hl hg' hsp (p.grid.fit.pos (Nat.zero_le _)) (g.flat_shot p.grid i) (g.flat_shot p.grid (i+1))
    ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _)))
    (p.grid.ordered (Nat.le_succ i)) (p.grid.interval (i+1)).2
  exact h₁.weaken (mul_le_mul_of_nonneg_left he'₁ (sq_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTaylorFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.path_under_fluctuations {u : ℝ} (h : SensorSetup W φ m B K u)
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
        d.room.self_of_nhds.ScalarRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a ∧
        d.room.self_of_nhds.EndRates e r₀ N a K₀ ∧ (d.ActualRows p e a C₀ K₀ H → d.Fluctuations p e a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_centers hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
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

end Board
end Gauge
end Critical.Shield.Method.Vary

