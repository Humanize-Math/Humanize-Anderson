import Critical.SpatialRestartPairUndo
import Critical.SpatialRestartPairQuote
import Critical.TransitArcDuoZones
import Critical.TransitArcDuoFace

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairBandsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderPairBandsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

open Feed (duoScale Wide)

theorem Line.pair_smooth [IsFiniteMeasure μ] (hh : Line μ U) (hv : bands U = slots s V)
    (hc : CellBudget s r C) (hb : PairBudget N σ (overhead C r*A))
    (h₁ : Two s r (A*(1/Real.sqrt N)^2)
      (fun a b => pair μ (U a).value (U b).value))
    (h₂ : Two s r (A*(1/Real.sqrt N)*duoScale N σ) (fun a b => d2 μ (U a) (U b))) :
    PairSmooth μ V s N σ := by
  intro k i j l a hk h hi hj hl ha
  have he (v w : I) := congrFun (congrFun hv v) w
  simp only [bands,slots] at he
  constructor
  · have hm := h₁.undo hc hh.plain_pair hk h hi hj hl ha
    simp only [he,scale,two,zero,Complex.ofReal_one,one_mul] at hm
    rw [← mul_assoc,restore_pair,one_mul] at hm
    exact hm.trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hb.plain (Real.sqrt_nonneg _)))
  · have hm := h₂.undo hc hh.variational_pair hk h hi hj hl ha
    simp only [he,marked_two,zero,Complex.ofReal_one,one_mul] at hm
    rw [← mul_assoc,restore_pair,one_mul] at hm
    exact hm.trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hb.marked (Real.sqrt_nonneg _)))

theorem Valid.pair_smooth [IsProbabilityMeasure μ] {Y : Tap → Slot Ω}
    (hy : Valid μ Y s (1/Real.sqrt N) (duoScale N σ) (allowanceScale N))
    (hh : Line μ U) (hv : bands U = slots s V) (hn : Wide N) (hs : 0 ≤ σ)
    (hv' : ∀ a, (U a).value = (Y a).value)
    (hd : ∀ a b, d2 μ (U a) (U b) = d2 μ (Y a) (Y b)) :
    PairSmooth μ V s N σ := by
  obtain ⟨r,C,A,hc,ha,ht,hu,h⟩ := hy
  have hp : 1 ≤ massFactor A :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have hn' := zero_lt_one.trans_le hn.1
  have hm := h.costs hc.large hc.positive ha (by positivity)
    (mul_nonneg (by positivity) hs) hu le_rfl
  refine hh.pair_smooth hv hc (pair_budget hn hs (one_le_mul_of_one_le_of_one_le hc.one hp) ht)
    ?_ ?_
  · simpa only [hv'] using hm.second
  · simpa only [hd] using hm.second'

end Warm
end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharpPairLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)

open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
local notation "η₁" => (1/100000000 : ℝ)

theorem pair_lift {D c : ℝ}
    (ho : ∀ᶠ N in atTop, DuoOrdinary W φ m B J R D c N)
    (_hD : 1 ≤ D) (hc : 0 < c) (hf : 0 < f) (hd : 0 ≤ d₀) :
    ∀ᶠ N in atTop, PairLift W φ m B J R f d₀ N := by
  obtain ⟨K,hK⟩ := Cubic.Warm.ledger
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (RawMotion.travel_all W φ m B)
  have he := Cubic.Warm.covered (lt_min hc hf) (hd.trans (le_max_right D _))
  filter_upwards [ho,hK,he,Cubic.Feed.wide,eventually_ge_atTop A₀,
    eventually_ge_atTop (4*φ.radius)] with N hm hk hr hn ht hφ
  intro M θ g x u σ p hi hx h hw hs s₀ X j hj y hy hl hu hp
  obtain ⟨Γ,I,hΓ,n,d,c₁,hw₁⟩ := hp
  have ha : h.data.i.ε * φ.radius < 1 / 2 := by
    have hh : h.data.i.ε = Real.exp (-(-(-M))) := record_scale h.pos x
    rw [hh,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [hn.1,hφ,p.low,Real.add_one_le_exp M]
  obtain ⟨b,hb,_⟩ := h₀ M (ht.trans p.low) h ha d hj.le hy
  have hI : Cubic.Warm.Interval N η₁ (min c f) (max D d₀) (radiusTime y) K := by
    refine ⟨hk,hr le_rfl,?_,?_⟩
    · exact pow_le_one₀ (Real.exp_pos y).le (Real.exp_le_one_iff.mpr
        (hu.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) g.pos.le)))
    rw [radiusTime,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast;linarith only [p.high,hl,hn.1])
  have hg : 0 ≤ max D d₀ := hd.trans (le_max_right _ _)
  let v := forward s₀ x.2.1 X
  have hp₀ := zero_lt_one.trans_le hn.1
  have hp₁ : 0 ≤ 1/Real.sqrt N := by positivity
  have hp₂ : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have hu' := hI.valid (hw₁.openings hn.1 (min_le_right _ _) (le_max_right _ _) hg
    (hm p hi hx h hj hy hl hu (by norm_num) (min_le_left _ _) (le_max_left _ _)
      (d.response j) c₁ v)) hp₁ hp₂
  have hc' := h.form_calibrated (d.response j) c₁ hw hj.le hy v
  exact hu'.pair_smooth (h.form_line hw hj.le hy v) (h.form_bands hj.le hy s₀ X) hn hs
    (fun z => (hc' z).value) (fun z w => (hc' z).second hb (hc' w))

open Alarm.OffBall Alarm.OffBall.Source
open Outer.Modulation

theorem pair_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) {R : ℝ} :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), ∀ d ≥ (0:ℝ),
      ∀ᶠ N in atTop, PairLift W φ m B J R f d N := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  obtain ⟨D',c',hD',hc',ho⟩ := duo_ordinary ht hu b (R:=R) (by linarith only [hJ])
  exact fun _ hf _ hd => pair_lift ho hD' hc' hf hd

end Room
end Gauge
end Critical.Shield.Method.Vary
