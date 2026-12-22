import Critical.TangentDuoMix
import Critical.TangentDuoLedger
import Critical.SpatialRestartMacroWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance duoDecaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoDecayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


local notation "η₁" => (1/100000000 : ℝ)

/-- On a quiet interval of length 32 log A a single row at its left edge pays
for the two local tests, one on the original sample, the other on twins. -/
theorem earlier_quiet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : LensCharges q) (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H F ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → A ≤ 2*N → A ≤ -w.1 → 0 < H → 1 ≤ F → ρ ≤ a₀.κ/6000 →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      ∀ r : s.Shot (t-32*Real.log A),
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace
        (t-32*Real.log A)))) (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive
        (Real.exp (a₀.κ/12000*N^((η₁)/2))*H) →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      h.QuietWindow 34 l (h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p)
        p N (η₁) θ ρ F t H D := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (earlier_test q Ω a₀ c D)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  have he := tendsto_rpow_atTop (half_pos hθ)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    he.eventually (eventually_ge_atTop (2*φ.radius)),
    he.eventually (eventually_ge_atTop m.d.φ.radius),terminal_budget a₀ c]
    with N hn₀ hn₁ hn hN ha hD hπ hφ hm hc A H F ρ w s h D₀ b hs hn' hA hw hH hF hρ
      k X v a hv l hl t ht hy hk r hrow p hp R hz hR hu
  obtain ⟨hi,hgap,_⟩ := terminal_past_time hl ht r
  refine ⟨_,hi,hgap,?_⟩
  intro S T
  have hr := h₁' A (hn₁.trans hn') s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha' := s.pos
  have hn₂ : 1 ≤ N := by linarith only [hn]
  have hA' := hn₂.trans hn'
  have hn₃ := zero_lt_one.trans_le hn₂
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA' (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp (hπ.trans hn')
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-(t-32*Real.log A)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  let Y := Real.exp (a₀.κ/12000*N^((η₁)/2))*H
  have hY : H ≤ Y := by
    have := a₀.hκ
    exact le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨hlag,hb,hb'⟩ := terminal_time h r (hn.trans hn')
  have hz' := narrow_zone (θ:=(η₁)) (by norm_num) (Real.exp_pos t) hn₂ hF hz
  have hR' : R ≤ A^3*Real.exp t := by linarith only [Real.exp_pos t,hz',hR,hd']
  have hv' := h₀' A (hn₀.trans hn') b hr r hv hH hY hrow
    (by linarith only [hy.2,Real.log_nonneg hA']) hlag hz' hR.le
  have hp' := Real.rpow_le_rpow hn₃.le hn' (half_pos hθ).le
  have he' := b.terminal_agree hd hs k X v a hw hl ht hk hθ (hφ.trans hp') (hm.trans hp')
    (ha.trans hn') hu p.1 r hR'
  obtain ⟨hcost,hcost'⟩ := b.earlier_mix hd hs r hi hl ht hw hk hθ (hφ.trans hp')
    (hm.trans hp') (ha.trans hn') hu hv hH hr hβ hsmall a₀ hb hv' p (hp.trans hd')
    (he'.mono fun _ hz h₁ h₂ f h' => (hz h₁.1 h₂.1 h₁.2 h₂.2 f h').1)
  have hp₀ := (h.contact r.bound r.arc).positive
  have hs'' : (h.contact r.bound r.arc).S ≤ Real.exp t^2 := by linarith only [hb,hp₀]
  have hq₀ := hc hn₂ hn' hA hH.le hp₀ hsmall.1 hs'' hs₀ hb' (hH.le.trans hY) le_rfl hF hρ hz
  change transferCost a₀ A c H (h.contact r.bound r.arc).S t Y R ≤ T/8 at hq₀
  refine ⟨fun hxy => (hcost hxy).mono ?_,hcost'.mono ?_⟩
  · have hq₁ := (hcost hxy).pos
    linarith only [hq₀,hq₁]
  linarith only [hq₀]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
