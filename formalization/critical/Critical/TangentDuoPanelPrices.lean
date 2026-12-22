import Critical.TangentDuoPanelPair
import Critical.SpatialRestartSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelOldPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

theorem SensorSetup.suffix_prices {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ t f : ℕ, 60 ≤ f →
    ∀ᶠ N in atTop, ∀ {A M C D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C A θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      let H := duoScale N σ
      ∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        (e ≠ 0 → ∀ l ∈ p.faces i, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
          p.LargeSlots i l X H χ u ∧
          ∀ j < l, ∀ hj : j+1 < s.grid.k,
            A^f*s.grid.t (j+1) ≤ s.grid.t (l+1) →
            s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (j+1) →
            let q₁ := s.full_trial hj
            let T := p.earlierMark (p.panelIndex i j) X (0,e,0) a q₁
            ∀ z : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
              (s.grid.firstFace (p.grid.atTime (i+1))))) 128
              (fun ω => Reading.report (d.room.self_of_nhds.contact q₁.bound q₁.arc).positive
                (T ω) z) (A^(t+offsetDegree χ A)*H)) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (reserve A H) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  let c := frozenExponent q m.H K
  have hc : 0 ≤ c := frozenExponent_nonneg m K
  have hrp := restartPrice_nonneg m K
  have hu : c+13 ≤ u := (by linarith : c+13 ≤ c+234).trans g.large'
  filter_upwards [g.suffix_coded hsc hB family hnorm hT hh hδ hβ hg hd,
    ht.eventually (terminal_safe hrp family hh hB hδ hβ hT hcover.1 hcover.2)] with R hR hs
  filter_upwards [hR,ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J hJ' hs hJ
  obtain ⟨n,hn,χ,hχ,hp⟩ := hJ'
  refine ⟨n,hn,χ,hχ,?_⟩
  intro θ hθ hθ₁ t f hf
  let o := f+2+2*(4*n)
  let d₁ := order o ((o+2)*(6*n+7))
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hs.and
    ((panel_ahead W φ m B hd hβ hθ hθ₁ c d₁).and
    ((terminal_size W φ m B hnorm (by linarith only [hh])).and (panel_high W φ m B g.localized))))
  filter_upwards [hp θ hθ hθ₁ t f (by omega),eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hp hA hN h₂
  intro A M C D₀ σ x s d p hD hsig hline hP hr hg hq hrun b r v L hσ hm hL hl e X a H i hi hD₁ hentry
  refine hp d p hD hsig hline hP hr hg hq hrun (L:=L) (v:=v) hσ hm hL hl i hi hD₁ ?_
  intro hne
  obtain ⟨hs,he,hsize,hwide⟩ := h₀ A (hA.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨hH,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH₀ : 0 < H := hσ.trans_le hH
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hX := hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hF : |a| ≤ H := (ha hne).trans hH
  rw [hfwd] at hX
  have hY := hsize p hH₀.le hs₀ (X:=X) hX hF
  have hZ := hwide p hH₀.le hs₀ (X:=X) hX hF
  have hsafe := hs d.room.self_of_nhds hs' hrun
  have hlt : s.grid.firstFace (p.grid.atTime (i+1)) ≤ s.grid.firstFace (-β*A) := by
    have hh := p.terminal_levels (show i+1 ≤ p.grid.part.count from hi)
    change _ ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hh
    rwa [p.grid.last] at hh
  have hs₁ := hsafe _ hlt
  have hs₂ : -(restartPrice m K + 2)*A ≤ -256*((c+64)*A) := by
    change -(1024*(c+64)+2)*A ≤ _
    linarith only [mul_nonneg hc s.pos.le,s.pos]
  intro l hl hafter
  obtain ⟨hslots,hahead⟩ := hentry hne l hl hafter
  refine ⟨hslots,?_⟩
  intro j hj hj' hmin hmax
  exact he p hP.1 hl hj hj' hf hmin hH₀ hu (hs₁.trans (Real.exp_le_exp.mpr hs₂))
    (hY _) (hZ _) (hahead j hj hj' hmin hmax)

end Board
end Gauge
end Critical.Shield.Method.Vary
