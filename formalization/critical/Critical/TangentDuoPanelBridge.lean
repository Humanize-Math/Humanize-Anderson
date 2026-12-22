import Critical.TangentDuoPanelUse
import Critical.TangentDuoTiming
import Critical.TangentDuoTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.suffix_coded {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ t f : ℕ, 1 ≤ f →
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
      let E := toMeasurable ν₀ (d.room.self_of_nhds.cloud (s.grid.firstFace (-β*A)) n
        (f+2+2*(4*n)))
      ∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        (e ≠ 0 → ∀ l ∈ p.faces i, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
          p.LargeSlots i l X H χ u ∧
          ∀ j < l, ∀ hj : j+1 < s.grid.k,
            A^f*s.grid.t (j+1) ≤ s.grid.t (l+1) →
            s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (j+1) →
            frozenAhead s j l (t+offsetDegree χ A)
              (order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H 1
              ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace (p.grid.atTime (i+1))))) E
              (p.earlierMark (p.panelIndex i j) X (0,e,0) a (s.full_trial hj))) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (reserve A H) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 24 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  have hw : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have he := panel_history_of_slots W φ m hB family K g.spatial hT hh hδ hβ hd hw g.localized
  filter_upwards [g.suffix_slices hsc hB family hnorm hT hh hδ hβ hg hd,
    terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    ht.eventually he] with R hR hc hs he
  filter_upwards [hR,hc,ht.eventually hs,ht.eventually he,eventually_ge_atTop (0:ℝ)]
    with J hJ' hc hs he hJ
  obtain ⟨n,hn,χ,hχ,hp⟩ := hJ'
  refine ⟨n,hn,χ,hχ,?_⟩
  intro θ hθ hθ₁ t f hf
  let o := f+2+2*(4*n)
  let d₁ := order o ((o+2)*(6*n+7))
  have hχ' := offset_pos hχ
  have hh₁ : ∀ᶠ A in atTop, A^(1+13:ℕ) ≤ Real.exp (offsetGain χ/2*A) := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1+13:ℕ))
      (offsetGain χ/2) (by positivity)).eventually
        (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      one_mul] at ha
    exact ha
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hc.and (hs.and ((he hχ hθ hθ₁ o d₁ t).and
    ((account W φ m B).and ((terminal_size W φ m B hnorm (by linarith only [hh])).and
    ((panel_high W φ m B g.localized).and (hh₁.and (Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))))))
  filter_upwards [hp θ hθ t f hf,eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hp hA hN h₂
  intro A M C D₀ σ x s d p hD hsig hline hP hr hg hq hrun b r v L hσ hm hL hl e X a H E i hi hD₁ hentry
  refine hp d p hD hsig hline hP hr hg hq hrun (L:=L) (v:=v) hσ hm hL hl i hi ?_
  intro hne
  obtain ⟨hc,hs,he,hacc,hsize,hwide,hfee,hreport⟩ := h₀ A (hA.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hH,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH₀ : 0 ≤ H := hσ.le.trans hH
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hX := hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hF : |a| ≤ H := (ha hne).trans hH
  have hY := hsize p hH₀ hs₀ (X:=X) hX hF
  rw [hfwd] at hX
  have hZ := hwide p hH₀ hs₀ (X:=X) hX hF
  have hsafe := hs d.room.self_of_nhds hs' hrun
  have hA₁ : N^(1/50:ℝ)*σ ≤ A^1*H := by
    have hu : 1 ≤ N := by linarith only [hN]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1/50:ℝ) ≤ 1)
    rw [Real.rpow_one] at h₁
    rw [pow_one]
    exact mul_le_mul (h₁.trans d.fit.low) hH hσ.le s.pos.le
  have hobs : ∀ k ≤ i, ∀ y, Bound ((ν₀).restrict
      (d.room.self_of_nhds.safe (s.grid.firstFace (p.grid.atTime k))))
      128 (p.terminalReading k X y) (Real.exp (offsetGain χ/2*A)*H) := by
    intro k hk y
    have hlt : s.grid.firstFace (p.grid.atTime k) ≤ s.grid.firstFace (-β*A) := by
      have hh := p.terminal_levels (hk.trans hi.le)
      change s.grid.firstFace (p.grid.atTime k) ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hh
      rwa [p.grid.last] at hh
    exact (p.terminal_reading_bound (hY k) ((hD₁ k hk).trans hA₁) hH₀ hD
      (hacc s) hreport (hsafe _ hlt) y).mono (mul_le_mul_of_nonneg_right hfee hH₀)
  have hden := fun k (hk : k < i+1) =>
    hc d.room.self_of_nhds p.room hP hq' hrun (s.flat_shot p.grid k) (p.terminal_before (hk.trans_le hi))
  intro l hl hafter j hj hj' hmin hmax
  obtain ⟨hslots,hahead⟩ := hentry hne l hl hafter
  exact ⟨p.panelIndex i j,(p.panel_index_base i j).2,hahead j hj hj' hmin hmax,
    he p hs' hrun hi hden (v:=(0,e,0)) (E:=E) rfl ((le_abs_self a).trans hF) hu
      (measurableSet_toMeasurable _ _) hZ hobs hl hslots hj hmax⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
