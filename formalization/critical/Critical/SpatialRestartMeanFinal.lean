import Critical.SpatialRestartMeanSpec
import Critical.SpatialRestartPairFinal
import Critical.TransitArcDuoZones
import Critical.TransitArcDuoFace

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderMeanBandsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderMeanBandsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

open LinearFlow.Meter (metricSymbol symbol_zero)
open Match (project)
open TwoLoop.Return.Difference.Fourth

theorem unit_frequency (h : k ≠ 0) : 1 ≤ frequency k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change k i ≠ 0 at hi
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => (gridPoint (2*Real.pi/1) k i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hk : 1 ≤ |(k i:ℝ)| := by
    have hu : 1 ≤ |k i| := by have := abs_pos.mpr hi;omega
    exact_mod_cast hu
  have hp : 1 ≤ |2*Real.pi| := by
    linarith only [Real.one_le_pi_div_two,le_abs_self (2*Real.pi)]
  have he := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hp hk) (n:=2)
  simpa only [gridPoint,div_one,← abs_mul,sq_abs] using he

theorem thermal_small {f : I → ℝ} (h : ThermalVariation f s s A) (hs : 0 < s)
    (hk : s*frequency k ≤ 1) :
    s*|f k - f 0 + metricSymbol (project f) k| ≤ 8*A * (s*frequency k)^2 := by
  by_cases hz : k = 0
  · rw [hz,sub_self,symbol_zero,zero_add,abs_zero,mul_zero]
    have := h.positive
    positivity
  have hf := unit_frequency hz
  have hw : (1+frequency k)^2 ≤ 4*frequency k^2 := by nlinarith only [hf,sq_nonneg (frequency k-1)]
  have hp : 1/2 ≤ Thermal.damp s k := by
    unfold Thermal.damp
    linarith only [hk,Real.add_one_le_exp (-(s/16)*frequency k)]
  have hm := (mul_le_mul_of_nonneg_right hp (abs_nonneg (remainder f k))).trans
    ((h.fourth.test k).trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hs.le h.positive)))
  have he : f k - f 0 + metricSymbol (project f) k = remainder f k := by
    rw [remainder,TwoLoop.Physical.bowl,sub_neg_eq_add]
    rfl
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hm hs.le]

open Feed (duoScale Wide)
open Origin (root)

structure SymbolBudget (N σ A B : ℝ) : Prop where
  plain : 8*(4000257*(20480*(2048*A))) ≤ root N^5/Real.sqrt N
  marked : 8*(4000257*(20480*(2048*B))) ≤ root N^15*σ

theorem symbol_budget (hn : Wide N) (hs : 0 ≤ σ) (ha : 1 ≤ A)
    (ht : 2048000000*4000257*A^2 ≤ allowanceScale N) :
    SymbolBudget N σ (A*(1/Real.sqrt N)) (A*duoScale N σ) := by
  have hr : 1 ≤ root N := Real.one_le_rpow hn.1 (by norm_num)
  have he : allowanceScale N ≤ root N :=
    Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)
  have hu : 8*(4000257*(20480*(2048*A))) ≤ root N^5 := by
    refine le_trans ?_ (le_self_pow₀ hr (by decide))
    linarith only [ht,he,ha,sq_nonneg (A-1)]
  constructor
  · exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _))
  · unfold duoScale
    have hr' := zero_le_one.trans hr
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ root N^10*σ)).trans_eq (by ring))

theorem density_plain [IsFiniteMeasure μ] (h : Line μ U) (hc : meanWeight s (spatialValue μ U) ≤ C) :
    Density s C (fun k => (avg μ (bands U k k).value).re) := by
  have hh : Represent (fun a : Tap => avg μ (U a).value) := h.top.represent le_top
  have he : Continuous (spatialValue μ U) := by
    obtain ⟨f,hf⟩ := hh
    rw [show spatialValue μ U = (f : Ends → ℂ) from funext fun z => hf (sample z)]
    exact f.continuous
  refine Density.of_kernel (ν) (fun z => z.1-z.2) (spatialValue μ U)
    (measurable_fst.sub measurable_snd) he.measurable ?_ hc ?_
  · have hw : Continuous (fun z : Ends => charWeight s (z.1-z.2)) := by
      unfold charWeight;fun_prop
    exact (hw.mul he.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro k
  have hw : Continuous (fun z : Ends => compactTorusCharacter 1 k (z.1-z.2)) := by
    simp_rw [← phase_diag]
    exact (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn k).comp continuous_snd)
  have hi := (he.mul hw).integrable_of_hasCompactSupport (μ:=(ν)) (HasCompactSupport.of_compactSpace _)
  unfold bands
  rw [hh.read k k]
  simp_rw [phase_diag,mul_comm (compactTorusCharacter 1 k _)]
  exact (integral_re hi).symm

theorem warm_values (μ : Measure Ω) (D : Channels Ω) (s : ℝ) :
    (fun k => (avg μ (slots s D k k).value).re) =
      smooth s (fun k => (Feed.Z μ D k).re) := by
  funext k
  have hl : leg s k * leg s k = Real.exp (-(s/16)*frequency k) := by
    rw [leg,← Real.exp_add];congr 1;ring
  simp only [smooth,Feed.Z,slots,scale,mean,← Complex.ofReal_mul,hl,Complex.re_ofReal_mul]

theorem Line.thermal_mean [IsFiniteMeasure μ] (h : Line μ U) (hv : bands U = slots s V)
    (hs : 0 < s) (hu : s ≤ 1) (h₁ : meanWeight s (spatialValue μ U) ≤ A)
    (h₂ : amount μ U s ≤ B) :
    ThermalVariation (even (fun l => (Feed.Z μ V l).re)) s s (4000257*(20480*(2048*A))) ∧
    ThermalVariation (paired μ V) s s (4000257*(20480*(2048*B))) := by
  have hp := ((density_plain h h₁).stencil hs).variation
  have hm := ((density_mean h h₂).stencil hs).variation
  change Variation (paired μ (bands U)) s s _ at hm
  rw [hv,smooth_slots] at hm
  have he (f : I → ℝ) : even (smooth s f) = smooth s (even f) := by
    funext k
    simp only [even_apply,smooth,opposite_frequency]
    ring
  rw [hv,warm_values,he] at hp
  exact ⟨restore_thermal hp hs hu,restore_thermal hm hs hu⟩

def RealModes (f : I → ℂ) : Prop := ∀ k : I, (even (fun l => (f l).re) k : ℂ) = f k

theorem real_modes {f : I → ℂ} (ha : ∀ k, conj (f k) = f k) (hb : ∀ k, f (-k) = f k) :
    RealModes f := by
  intro k
  rw [even_apply,hb,add_self_div_two]
  have hi := congrArg Complex.im (ha k)
  rw [Complex.conj_im] at hi
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im];linarith only [hi])

theorem thermal_test {f : I → ℂ} (h : RealModes f)
    (hu : ThermalVariation (even fun k => (f k).re) s s A) (hs : 0 < s)
    (hk : s*frequency k ≤ 1) :
    s*‖f k - f 0 + (LinearFlow.Meter.metricSymbol (project (even fun i => (f i).re)) k:ℂ)‖ ≤
      8*A * (s*frequency k)^2 := by
  have he := thermal_small hu hs hk
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_add,Complex.ofReal_sub,h k,h 0] at he
  exact he

theorem Valid.measured [IsProbabilityMeasure μ] {Y : Tap → Slot Ω}
    (hy : Valid μ Y s (1/Real.sqrt N) (duoScale N σ) (allowanceScale N))
    (hh : Line μ U) (hv : bands U = slots s V) (hn : Wide N) (hs : 0 ≤ σ)
    (hv' : spatialValue μ U = spatialValue μ Y)
    (hd : spatialMean μ U = spatialMean μ Y)
    (hz : RealModes (Feed.Z μ V)) (hb : RealModes (Feed.B μ V)) : MeasuredMean μ V s N σ := by
  obtain ⟨r,C,A,hc,ha,ht,hu,h⟩ := hy
  have hp : 1 ≤ massFactor A :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have hn' := zero_lt_one.trans_le hn.1
  have hm := h.costs hc.large hc.positive ha (by positivity)
    (mul_nonneg (by positivity) hs) hu le_rfl
  let L := overhead C r*massFactor A
  have he : meanWeight s (spatialValue μ U) ≤ L*(1/Real.sqrt N) := by
    rw [hv']
    exact (hm.first.weighted hc).trans_eq (by unfold L;ring)
  have he' : amount μ U s ≤ L*duoScale N σ := by
    rw [amount,hd]
    exact (hm.first'.weighted hc).trans_eq (by unfold L;ring)
  obtain ⟨h₁,h₂⟩ := hh.thermal_mean hv hc.positive hc.small he he'
  have hv := symbol_budget hn hs (one_le_mul_of_one_le_of_one_le hc.one hp) ht
  intro k hk
  have hp := thermal_test hz h₁ hc.positive hk
  rw [even_project] at hp
  exact ⟨hp.trans (mul_le_mul_of_nonneg_right hv.plain (sq_nonneg _)),
    (thermal_test hb h₂ hc.positive hk).trans
      (mul_le_mul_of_nonneg_right hv.marked (sq_nonneg _))⟩

end Warm
end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharpMeanLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Physical Outer.Residual
open scoped ComplexConjugate
local notation "e" => torusOperatorMode 1

theorem ordinary_reflect (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    Cubic.Feed.Z law₀ (h.records s₀ X j y) (-k) = Cubic.Feed.Z law₀ (h.records s₀ X j y) k := by
  rw [h.ordinary_mean s₀ X hj hy,h.ordinary_mean s₀ X hj hy]
  refine congrArg (fun z : ℝ => (z:ℂ)) (integral_congr_ae (.of_forall fun z => ?_))
  let T := (h.contact hj hy).field z
  have ht := LoopReflection.real_field h hj hy z
  change (⟪e (-k), T (e (-k))⟫_ℂ).re = (⟪e k,T (e k)⟫_ℂ).re
  rw [← Complex.conj_re (⟪e k,T (e k)⟫_ℂ),← inner_unitTorusL2Conjugation]
  unfold T
  rw [ht,unitTorusL2Conjugation_mode]

theorem ordinary_modes (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    RealModes (Cubic.Feed.Z law₀ (h.records s₀ X j y)) := by
  refine real_modes (fun k => ?_) (h.ordinary_reflect s₀ X hj hy)
  rw [h.ordinary_mean s₀ X hj hy,Complex.conj_ofReal]

include hw in
theorem marked_modes (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    RealModes (Cubic.Feed.B law₀ (h.records s₀ X j y)) :=
  real_modes (h.records_real hw hj s₀ X y) (LoopReflection.real_tangent h hw hj hy s₀ X)
variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
local notation "η₁" => (1/100000000 : ℝ)

theorem mean_lift {D c : ℝ}
    (ho : ∀ᶠ N in atTop, DuoOrdinary W φ m B J R D c N)
    (_hD : 1 ≤ D) (hc : 0 < c) (hf : 0 < f) (hd : 0 ≤ d₀) :
    ∀ᶠ N in atTop, MeanLift W φ m B J R f d₀ N := by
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
  exact hu'.measured (h.form_line hw hj.le hy v) (h.form_bands hj.le hy s₀ X) hn hs
    hc'.ordinary (hc'.differentiated hb)
    (h.ordinary_modes s₀ X hj.le hy) (h.marked_modes hw s₀ X hj.le hy)

open Alarm.OffBall Alarm.OffBall.Source
open Outer.Modulation

theorem mean_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) {R : ℝ} :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), ∀ d ≥ (0:ℝ),
      ∀ᶠ N in atTop, MeanLift W φ m B J R f d N := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let tail : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : tail.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J tail b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he tail hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ tail (le_max_right _ _) hu)
  obtain ⟨D',c',hD',hc',ho⟩ := duo_ordinary ht hu b (R:=R) (by linarith only [hJ])
  exact fun _ hf _ hd => mean_lift ho hD' hc' hf hd

end Room
end Gauge
end Critical.Shield.Method.Vary
