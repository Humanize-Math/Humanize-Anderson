import Critical.TransitBoardJumpChanges
import Critical.TransitBoardJumpReport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpEighthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance boardJumpEighthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpEighthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]


open Alarm.OffBall

theorem end_grid_eighth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (cloudRate m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {K : ℝ} (hC : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ d₀ : ℝ, 32 ≤ d₀ ∧ ∀ {D : ℝ}, d₀ ≤ D →
    ∀ ε : ℝ, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      θ ≤ 1/5000000000 → CommonDecision h → ∀ {l : ℕ}, s.terminalCut ≤ l → s.terminalCut < s.grid.k →
      ∀ (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l), t = -β*A → -A/100 ≤ t-1 →
      ∀ {k : ℕ} {X : Column} {v : Input} {a N H : ℝ},
      1 ≤ N → N ≤ A → 0 ≤ H →
      k = 0 ∨ s.grid.firstFace (b.grid.atTime k) ≤ s.grid.firstFace (t-D*Real.log A) →
      b.EarlierSize k X v a H (2*historyExponent m+60) →
      b.GridReadings k X v a N H ε (t-1) D →
      ∀ p : Ends, Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8
        (h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p)
        (Real.exp (β*A/256)*H/(radiusTime t)^3) := by
  let g := β/1024
  have h₀ : 0 < g := div_pos q.beta (by norm_num)
  have hc₀ : 0 ≤ cloudRate m := by
    unfold cloudRate
    have := historyExponent_nonneg m
    positivity
  obtain ⟨C,_,hf⟩ := frozen_ready W φ m B zero_lt_one K hC hL family
  obtain ⟨γ,hγ,hop⟩ := Room.open_port q
  obtain ⟨U,hU⟩ := grid_aligned q
  obtain ⟨B₀,_,hreport⟩ := end_aligned_report q (2*historyExponent m+60)
  have hs := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (late_survey W φ m hB family hc₀ hc hT hh hδ hu hg)
  filter_upwards [hs] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨n₀,_,hscan⟩ := hj
  let n := n₀+2
  refine ⟨max 32 (thermalRange n:ℝ),le_max_left _ _,?_⟩
  intro D hD ε
  have hd₀ := (le_max_right _ _).trans hD
  filter_upwards [hf (thermalSpan n) n,hscan (panelPower n),hop,hreport,
    terminal_price_finish h₀ n (ε+U) B₀,end_aligned_changes q m n (ε+U) hγ h₀,
    ready_depths D 0 zero_lt_one,terminal_thin q,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    switch_ready W φ m B,terminal_probes (W:=W) (φ:=φ) (B:=B) m hL,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))]
    with A hF hscan hop hreport hlim hchg hbase hthin hlog hs hpr hβ
  intro s x h θ D₀ b hx hy hθ hdc l hl hc' hl' t ht heq ht' k X v a N H hn hr hH hk hE hG p
  have ha := hn.trans hr
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have htop : t ≤ -β*A := heq.le
  have hb : (-A,x,(0:State)) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one _).le,hx⟩
  have hprob := hscan s p' h hb (by linarith only [ht',htop]) (terminal_duty hy) b.room
  let F := toMeasurable (Seed.product P : Measure (ℕ → Ω))
    (h.cloud (s.grid.firstFace (-β*A)) n₀ (panelPower n))
  have hm : MeasurableSet F := measurableSet_toMeasurable _ _
  have hF₀ : (Seed.product P : Measure (ℕ → Ω)).real F ≤ Real.exp (-(cloudRate m)*A) := by
    unfold F Measure.real
    rw [measure_toMeasurable]
    exact hprob
  let E := h.safe l ∩ Fᶜ
  have he : MeasurableSet E := (h.safe_meas hl').inter hm.compl
  have hcloud₀ : ∀ z ∈ E, Cloud.CompactPast s.grid (fun r => h.mask r z)
      (s.grid.firstFace (-β*A)) n₀ (panelPower n) A :=
    fun z hz => Classical.byContradiction fun hc => hz.2 (subset_toMeasurable _ _ hc)
  have hcloud := fun z hz => end_density hc' (hcloud₀ z hz)
  obtain ⟨hs₀,hr₀⟩ := hthin htop
  have hport := hop h hl' ht (hs s) hs₀
  obtain ⟨δ,M,κ,l₀,he₁,hf₁⟩ := hF s
  have hP := hU b hn hH (fun {_} hx => (hthin hx).1) hG
  have hb₀ : b.grid.atTime 0 ≤ t-1 - D*Real.log A := by
    have hu := (hbase (A:=A) le_rfl).2.1
    have hg : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
    exact b.grid.first.trans_le (b.grid.fit.first_interval.2.trans (by
      linarith only [ht',hu,hg,hlog]))
  have hleft := (s.grid.onArc hl' ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hleft
  rw [RealAxis.HeatSymbol.time,neg_neg] at hleft
  have hi : ∀ j < l, radiusTime t ≤ A^(panelPower n)*s.grid.t (j+1) →
      b.Spaced (t-1) D n j := by
    intro j hj he
    have hv := end_panel_log hl' hj (D:=(panelPower n:ℝ)) le_rfl he
      ((s.grid.increasing (Nat.succ_le_of_lt hj) hl').trans hleft)
    exact b.grid_spacing hlog hθ (hj.trans_le hl') hd₀ hb₀
      (by linarith only [hv.1]) (by linarith only [hv.2])
  have hi' : b.Spaced (t-1) D n s.terminalCut := by
    have hh := s.cut_range.2.2 _ le_rfl hc'
    have hpos := mul_nonneg (Nat.cast_nonneg (panelPower n) : (0:ℝ) ≤ _)
      (by linarith only [hlog] : 0 ≤ Real.log A)
    exact b.grid_spacing hlog hθ hc' hd₀ hb₀
      (by linarith only [heq,hh,hpos]) (by linarith only [heq,hh])
  have hint := hchg b hn hr hH hE hP (hs s) hl' ht hport hl' hd₀ hi hk hd hdc
    (hpr s) he₁ hf₁ he inter_subset_left (fun z hz => (hcloud z hz).1) p
  have hterm := hreport b hH hE hP (hs s) hl' ht hs₀ hr₀ hl hc' heq hi'
    he inter_subset_left (fun z hz => (hcloud z hz).2) p hint
  have hrate := h.observation_time hl' ht
  change RealAxis.HeatSymbol.time (-t) ≤ 1 at hrate
  rw [RealAxis.HeatSymbol.time,neg_neg] at hrate
  have hfinal := hlim hn hr hH (Alarm.Mass.pos t) hrate
  rw [show 4*g*A = β*A/256 by unfold g;ring] at hfinal
  exact (terminal_release m ha hH (h.safe_meas hl') hm hF₀
    (hE.full hl' ht (hs s) hβ hport p) hterm).mono hfinal


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
