import Critical.TangentDuoDecay
import Critical.TangentDuoPast
import Critical.TangentDuoSize
import Critical.SpatialRestartMacroPhysical
import Critical.TangentDuoLater
import Critical.TangentDuoPath
import Critical.TangentDuoApprox
import Critical.TangentSlotNearMature
import Critical.SpatialRestartMacroRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoShortPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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
local instance duoShortPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoShortPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}

local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

def shortReadCost (a : LensCharges q) (S t Y : ℝ) :=
  S⁻¹*((a.L/S^2*(a.L/S^2))*(radialCost a.hκ*Real.exp t^4*Y))

theorem short_price (a : LensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t : ℝ}, N ≤ A → 0 ≤ H → 0 < S →
      S ≤ Real.exp t^2 → Real.exp t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      Real.exp t^2/S = Real.exp 1^2 →
      liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
        shortReadCost a S t (Real.sqrt (Cubic.Warm.reach N)*H) ≤
          Cubic.Warm.reach N*H/(radiusTime t)^3/8 := by
  let L := a.L^2*radialCost a.hκ*(Real.exp 1^2)^5
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (error_small a c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    Cubic.Warm.reach_large.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp Cubic.Warm.reach_large).eventually
      (eventually_ge_atTop (16*L))]
    with N hn hn' hr he A H S t hA hH hS ht hu hSt hEq
  have ha := hn'.trans hA
  have hp := Real.exp_pos t
  have hc := h₀' A (hn.trans hA) (N:=1) (g:=1) (R:=0) (ρ:=0) (F:=0) le_rfl
    ha (by rw [one_mul]; exact ha) hH hS ht (pow_le_one₀ hp.le hu) hSt
  have hm : Cubic.Warm.loss 1 0 0 (Real.exp t^2) 0 ≤ 2 := by
    simp only [Cubic.Warm.loss,Real.rpow_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
    linarith only [Real.exp_le_one_iff.mpr (show -(300*(1:ℝ)) ≤ 0 by norm_num)]
  have hL : 16*L ≤ Real.sqrt (Cubic.Warm.reach N) := by rw [Real.sqrt_eq_rpow]; exact he
  have hg : L * Real.sqrt (Cubic.Warm.reach N) ≤ Cubic.Warm.reach N/16 := by
    have hg' := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (Cubic.Warm.reach N))
    rw [mul_assoc, ←sq,Real.sq_sqrt (zero_le_one.trans hr)] at hg'
    linarith only [hg']
  have hb : shortReadCost a S t (Real.sqrt (Cubic.Warm.reach N)*H) =
      L * Real.sqrt (Cubic.Warm.reach N)*H/(Real.exp t^2)^3 := by
    unfold shortReadCost L
    rw [← hEq]
    field_simp
    ring
  rw [hb]
  unfold radiusTime
  simp only [insertionRate,one_pow,inv_one,one_mul] at hc
  have hf := hc.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hH)
    (pow_nonneg (sq_nonneg (Real.exp t)) 3)
  have hj := div_le_div_of_nonneg_right (le_mul_of_one_le_left hH hr)
    (pow_nonneg (sq_nonneg (Real.exp t)) 3)
  let B := Cubic.Warm.reach N*H/(Real.exp t^2)^3
  have hB : 0 ≤ B := (show 0 ≤ H/(Real.exp t^2)^3 by positivity).trans hj
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 2))) hi).trans ?_
  rw [show Cubic.Warm.reach N/16*H/(Real.exp t^2)^3 = B/16 by unfold B; ring]
  change B/128*2+B/16 ≤ B/8
  linarith only [hB]

theorem short_margin (hA : 2048 ≤ β*A) (hN : 1 ≤ N) (hH : 0 ≤ H) (t : ℝ) :
    Real.exp (β*A/128)*H/(radiusTime t)^3 * Real.exp (-(β*A/32)) ≤
      Cubic.Warm.reach N*H/(radiusTime t)^3/8 := by
  have hx : Real.exp (β*A/128)*Real.exp (-(β*A/32)) ≤ 1/8 := by
    rw [← Real.exp_add,show β*A/128 + -(β*A/32) = -(3*β*A/128) by ring,Real.exp_neg,
      one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 8)]
    linarith only [hA,Real.add_one_le_exp (3*β*A/128)]
  have hn : 1 ≤ Cubic.Warm.reach N := Real.one_le_rpow hN (by norm_num)
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hx.trans (div_le_div_of_nonneg_right hn
      (by norm_num : (0:ℝ) ≤ 8))) hH) (pow_nonneg (Alarm.Mass.pos t).le 3)
  convert hu using 1 <;> ring

local notation "back" => (t-1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem back_time (hA : 100 ≤ A) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (ht' : -A/100 ≤ t) : s.Shot (back) := by
  have hs : s.grid.logPoint 0 ≤ (back) := by
    refine (s.grid.logPoint_mono (Nat.zero_le _)).trans
      ((s.flat_shot b.grid 0).arc.1.trans ?_)
    rw [b.grid.first]
    exact b.grid.fit.first_interval.2.trans (by
      linarith only [hA,ht',Real.log_le_sub_one_of_pos s.pos])
  have hf := s.grid.first_spec hs ((sub_le_self t zero_le_one).trans
    (ht.2.trans (s.grid.logPoint_mono hl)))
  exact ⟨hf.1,hf.2⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem back_scale (h : s.Room w) (r : s.Shot (back))
    (hA : Real.exp 1^2 ≤ A) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) :
    let S := (h.contact r.bound r.arc).S
    4*S ≤ Real.exp t^2 ∧ Real.exp t^2/S = Real.exp 1^2 ∧
    s.grid.firstFace (back) ≤ l ∧ s.grid.t l ≤ A^(2*1)*s.grid.t (s.grid.firstFace (back)) := by
  intro S
  have hs : S = Real.exp (back)^2 := by
    change RealAxis.HeatSymbol.time (-(back)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hS : 0 < S := (h.contact r.bound r.arc).positive
  have hu : Real.exp t^2 = Real.exp 1^2*S := by
    rw [hs,←mul_pow,←Real.exp_add]
    ring_nf
  have ht₀ := (s.grid.onArc hl.le ht).before
  have hp := (s.grid.onArc r.bound r.arc).after
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  change S ≤ (1+10*q.setup.δ/2) * s.grid.t (s.grid.firstFace (back)) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  rw [hu,mul_div_cancel_right₀ _ hS.ne']
  refine ⟨mul_le_mul_of_nonneg_right ?_ hS.le,rfl,
    s.grid.first_le ((sub_le_self t zero_le_one).trans ht.2),?_⟩
  · have hx := Real.add_one_le_exp (1:ℝ)
    nlinarith only [hx]
  rw [hu] at ht₀
  rw [show 2*1 = (2:ℕ) by decide,sq,mul_assoc]
  refine ht₀.trans (mul_le_mul hA (hp.trans (mul_le_mul_of_nonneg_right hm
    (s.grid.pos _).le)) hS.le s.pos.le)

def PulseOne (k : ℕ) (X : Column) (v : Input) (a N H t : ℝ) : Prop :=
  ∀ r : s.Shot (t-1), ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (t-1)))) 128
    (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p)
    (Real.sqrt (Cubic.Warm.reach N)*H)

variable {b}

theorem EarlierSize.short (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (r : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : Alarm.Thermal.Slender t) {Y : ℝ} (a₀ : LensCharges q)
    (hb : 4*(h.contact r.bound r.arc).S ≤ (Real.exp t)^2)
    (hrow : HeatRows ((ν₀).restrict (h.safe (head₁))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive Y)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2) :
    let Q := terminalCalm h (head₁) l p.1 t
    let V := h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p
    let S := (h.contact r.bound r.arc).S
    Capped ((ν₀).restrict Q) 4 V
      (liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε S ((Real.exp t)^2) + shortReadCost a₀ S t Y) := by
  intro Q V S
  let o := h.contact r.bound r.arc
  let a' := h.contact hl.le ht
  let f := cooled a' o
  let g := b.earlierRead k X v a r (f p.1) (f p.2)
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hl.le _ _
  have hQ' : Q ⊆ h.safe (head₁) := fun _ hz => Shot.later_safe h hi hz.1
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : o.S ≤ a'.S := by unfold o; linarith only [ht₀,hb,(h.contact r.bound r.arc).positive]
  obtain ⟨hl₁,_⟩ := a₀.legs h r.bound hl.le r.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := hv.approximate hd hs r hr hβ hi hl.le ht p hxy hp.1 a₀.hD a₀.hγ
    a₀.hL a₀.hκ (a₀.shell h hl.le ht hp) hl₁
    (fun {_ _} hz => a₀.patch h hi hl.le r.arc ht hp hz hb')
  change Capped ((ν₀).restrict Q) 128 (fun z => V z - g z)
    (liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε S a'.S) at h₀'
  rw [ht₀] at h₀'
  have he : o.base^2 ≤ o.S^2 := by
    apply pow_le_pow_left₀ o.base_pos.le
    rw [o.base_eq]
    linarith only [Real.add_one_le_exp (-o.S)]
  have hL := div_nonneg a₀.hL (sq_nonneg o.S)
  have hh := hrow.tested (F:=f p.1) (G:=f p.2) a₀.hκ (Real.exp_pos t) hp.1 hL hL
    (.of_forall (hl₁ p.1)) (.of_forall (hl₁ p.2))
  exact joined_single hQ h₀' ((scale_result o.positive he hh).mono_measure
    (Measure.restrict_mono hQ' le_rfl))

/-- Restore the fourth moment of a current marked entry. The only moments
at other times are 128th moments one unit earlier in logarithmic radius. -/
theorem one_four (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (a₀ : LensCharges q) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → 0 < H →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → h.Activation l (Real.exp (-β*A)) →
      b.PulseOne k X v a N H t →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      let V := h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 4 V (Cubic.Warm.reach N*H/(radiusTime t)^3/4) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 1))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (Real.exp 1^2),
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    eventually_ge_atTop (2048/β),short_price a₀ c]
    with N hn₀ hn hN he hD hπ h₂ hc A H w s h θ D₀ b hs hn' hH
      k X v a hv l hl t ht hy hact hrow p hp V h₈
  obtain ⟨hr,hh⟩ := h₀' A (hn₀.trans hn')
  specialize hr s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha := s.pos
  have hn₂ : 1 ≤ N := by linarith only [hn]
  have hA := hn₂.trans hn'
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp (hπ.trans hn')
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha,hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  have r := b.back_time (hn.trans hn') hl ht hy.1
  obtain ⟨hb,hb',hi,hgap⟩ := back_scale h r (he.trans hn') hl ht
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-(t-1)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  have hY : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (h.safe (s.grid.firstFace (t-1)))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive (Real.sqrt (Cubic.Warm.reach N)*H) :=
    ⟨b.earlier_measured k X v a r,by positivity,hrow r⟩
  have h₄ := hv.short hd hs r hi hl ht hr hβ hsmall a₀ hb hY p (hp.trans hd')
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : h.safe l ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace (t-1)) l p.1 t :=
    fun z hz => ⟨hz.1,h₀'' z hz.2⟩
  have hS := (h.contact r.bound r.arc).positive
  have hcost := hc hn' hH.le hS (by linarith only [hb,hS]) hsmall.1 hs₀ hb'
  have hβ' : 2048 ≤ β*A := by linarith only [(div_le_iff₀ hq).mp (h₂.trans hn')]
  refine (Twin.restored (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub ?_
    (h₄.mono hcost) (short_margin hβ' hn₂ hH.le t)).mono (le_of_eq (by ring))
  exact (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hp'
end FlatBoard

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room
/-- Each macro interval has a common direction for both boundary readings. -/
def LocalWindow (X : Column) (v : Input) (a N H c F : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (rtime k) (rtime (k+1)), t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l),
      TerminalRead h₀ hl ht v ((b.terminalMotion i X).response l) a N c F H

theorem local_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hd : DecisionJets W φ m B)
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) (P₀ : LensCharges q) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ (η₁) →
    ∀ᶠ N in atTop, ∀ {A H c F : ℝ} {x : State} {s : Gauge W φ m B A}
      {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      N ≤ A → A ≤ 2*N → 0 < H → 160 ≤ F → 0 < c → c ≤ P₀.κ/6000 →
      c*(163850*focusRatio m) ≤ β/128 → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      |a| ≤ H → b.Lagged X v a N H (P₀.κ/12000) → b.LocalWindow X v a N H c F := by
  filter_upwards [Room.physical_inner W φ m 34 family hh hB hδ hβ hT] with R hn
  filter_upwards [hn] with J hn
  intro θ hθ hθ'
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (hn.and ((terminal_size W φ m B hnorm (by linarith only [hh])).and
      ((Room.terminal_rings W φ m B).and terminal_log)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    earlier_quiet W φ m B hd P₀ hθ (2*historyExponent m+60) (163850*focusRatio m)]
    with N h₁ hN hφ hm hq
  intro A H c F x s h D₀ b hs hx hr hA hA' hH hF hc hc' hc'' hg X v hv a ha hh'
  obtain ⟨hn,hsz,hscale,hlog⟩ := h₀' A (h₁.trans hA)
  intro k hk t ht hy
  obtain ⟨i,hi,hu,hh''⟩ := hh' k hk t ht hy
  have he := hsz b hH.le hg hv (X:=X) ha i
  refine ⟨i,hi,?_⟩
  intro l hl hl' ht'
  have hu' : l < s.grid.k := by
    by_contra! hle
    have hu : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    exact (not_le.mpr hy.2) (hu.ge.trans ((s.grid.logPoint_mono hle).trans ht'.1))
  have hki := (b.terminal_levels hi).trans hl.1
  have hl₀ : l ≤ s.grid.firstFace (-β*A) := by
    have h₃ := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at h₃
    rw [b.grid.last] at h₃
    exact hl.2.trans h₃
  obtain ⟨hpos,hdep,hγ⟩ := focusRatio_ge m
  have htj := he.2 l hl'
  rw [←mul_assoc 2] at htj
  refine b.terminal_focused hd i X (neg_neg A).ge hu' hki (hφ.trans hA) (hm.trans hA) ht'
    (hscale.2 h hu' ht' hy.2.le) hpos hdep hγ hH.le he.1 htj hN hA ?_
  intro p hp
  obtain ⟨h₄,h₈⟩ := hh'' l hl hu' ht' p hp
  refine ⟨h₄,hn h hx hr hl₀ hu' ht' hN hA hA' hθ' (by norm_num) (by norm_num)
    hF hc hc'' hH.le h₈ ?_⟩
  have hold := b.terminal_past hlog hu' ht' hy.1
  have hrow := hu hold
  refine hq b hs hA hA' (neg_neg A).ge hH (by linarith only [hF] : 1 ≤ F) hc' he
    hu' ht' hy hki hold ⟨b.earlier_measured i X v a hold,?_,hrow⟩ p hp
  positivity

theorem finish_local (hβ : β ≤ 1/100000000) (hn : 1 ≤ N) (ha : N ≤ A)
    (hs : 0 ≤ σ) (hH : σ ≤ duoScale N σ) (hx : ‖x.2.1‖ ≤ 1)
    (hv : ‖((0,e,0):Input)‖ ≤ Real.exp (7*A)*σ) (hf : |Shot.factor A (r₀) x.2.1 X| ≤ σ)
    (hr : Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (a₀*A)))
    (hsafe : ∀ l ≤ last, (ν₀).real (h₀.safe l)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hcheck : TerminalCheck W φ m B A)
    (hstrip : b.LocalWindow X (0,e,0) (Shot.factor A (r₀) x.2.1 X) N
      (duoScale N σ) c F) :
    TerminalGoal h₀ e N σ c F a₀ := by
  let a := Shot.factor A (r₀) x.2.1 X
  have he (k : ℕ) (hk : k < endIndex) (t : ℝ)
      (ht' : t ∈ Set.Icc (rtime k) (rtime (k+1))) (hy : t ∈ Set.Ico (-A/100) (-β*A)) :
      ∃ i ≤ k, ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl' : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l),
      DirectionWindows W (h₀.adjustedForm ((b.terminalMotion i X).response l) a
        hl' ht (0,e,0)) N (η₁) c F (radiusTime t) (duoScale N σ) (Cubic.Warm.reach N) := by
    obtain ⟨i,hi,hg⟩ := hstrip k hk t ht' hy
    refine ⟨i,hi,?_⟩
    intro l hl hl' ht
    have hu : indices (k+1) ≤ last := by
      have hh := b.terminal_levels (show k+1 ≤ endIndex from hk)
      change indices (k+1) ≤ s.grid.firstFace (rtime endIndex) at hh
      rw [b.grid.last] at hh
      exact hh
    refine hcheck b (k:=i) (X:=X) hn ha (hs.trans hH) hx
      (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le))
      (hf.trans hH) hl' ht hy.2.le (hsafe l (hl.2.trans hu)) ?_
    exact hg l hl hl' ht
  constructor
  · intro l hl hl' t ht hy
    obtain ⟨k,hk,h₁,h₂⟩ := b.terminal_cover hl ht hy
    obtain ⟨i,_,hprice⟩ := he k hk t h₂ hy
    exact ⟨_,_,_,_,b.terminalMotion i X,a,hprice l h₁ hl' ht⟩
  intro l hl hl'
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := b.terminal_cell hβ hl
  have h₄ : s.grid.logPoint (l+1) ∈ Set.Icc (rtime k) (rtime (k+1)) := ⟨h₂.1,h₂.2.le⟩
  have hprev : l ∈ Set.Icc (indices k) (indices (k+1)) := ⟨h₁.1,h₁.2.le⟩
  have hsucc : l+1 ∈ Set.Icc (indices k) (indices (k+1)) :=
    ⟨h₁.1.trans (Nat.le_succ _),h₁.2⟩
  have hprice : Cubic.Warm.reach N*duoScale N σ/radiusTime (s.grid.logPoint (l+1))^3/2 ≤
      σ*Real.exp (a₀*A)/radiusTime (s.grid.logPoint (l+1))^3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
    exact div_le_div_of_nonneg_right hr (pow_nonneg (Alarm.Mass.pos _).le _)
  obtain ⟨i,hi,hg⟩ := he k hk _ h₄ h₃
  exact ⟨_,_,_,_,b.terminalMotion i X,a,b.terminalMotion_off X ((b.terminal_levels hi).trans h₁.1),
    by simpa only [zero_mul,Real.exp_zero,one_mul] using hf,
    fun p => ((hg l hprev hl'.le (s.grid.arc_right l) p).entry.capped.mono hprice),
    fun p => ((hg (l+1) hsucc hl' (s.grid.arc_left _) p).entry.capped.mono hprice)⟩

open Alarm.Selection Alarm.OffBall

/-- Only one physical observation is needed at each time. The same chosen
history is used on the two faces on either side of an insertion. -/
def Pulsed (X : Column) (v : Input) (a N H ε : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (rtime k) (rtime (k+1)), t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, b.ObservedAt i X v a N H ε t ∧ b.PulseOne i X v a N H t ∧
      ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
        (p : Ends), dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
          Capped ((ν₀).restrict (h₀.safe l)) 8
            (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
            (Real.exp (β*A/128)*H/(radiusTime t)^3)

theorem restore_four (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hd : DecisionJets W φ m B)
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A H ε : ℝ} {x : State} {s : Gauge W φ m B A}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      N ≤ A → 0 < H → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      |a| ≤ H → b.Pulsed X v a N H ε → b.Lagged X v a N H ε := by
  obtain ⟨P₀⟩ := Room.lens_charges q
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) family hh hB hδ hβ hT)
  filter_upwards [hh₀] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (hj.and (terminal_size W φ m B hnorm (by linarith only [hh])))
  filter_upwards [eventually_ge_atTop A₀,
    one_four W φ m B hd P₀ (2*historyExponent m+60) (163850*focusRatio m)]
    with N hn hq
  intro A H ε x s h θ D₀ b hs hx hy hA hH hg X v hv a ha hp
  obtain ⟨hact,hsz⟩ := h₀' A (hn.trans hA)
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have he₁ := s.grid.first_spec he₀ hstop.ge
  have r : s.Shot (-β*A) := ⟨he₁.1,he₁.2⟩
  specialize hact s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hact
  have h₀'' : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    hact s le_rfl rfl hx r le_rfl hy
  intro k hk t ht hy'
  obtain ⟨i,hi,hu,ho,h₈⟩ := hp k hk t ht hy'
  refine ⟨i,hi,hu,?_⟩
  intro l hl hl' ht' p hp'
  have hl₀ : l ≤ s.grid.firstFace (-β*A) := by
    have h₃ := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at h₃
    rw [b.grid.last] at h₃
    exact hl.2.trans h₃
  have hsize := hsz b hH.le hg hv (X:=X) ha i
  have hrow := h₈ l hl hl' ht' p hp'
  exact ⟨hq b hs hA hH hsize hl' ht' hy' (fun j hj => h₀'' j (hj.trans_le hl₀))
    ho p hp' hrow,hrow⟩
end FlatBoard

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}

local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm

open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even

variable {a₀ : ℝ}

/-- The measured directions are allowed to change at the seam. At a grid
jump we keep the direction from the same interval on both faces. -/
theorem local_arc {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}
    (b' : FlatBoard d.room.self_of_nhds θ D₀)
    (hβ : β ≤ 1/100000000) (hσ : 0 < σ)
    (hm : cellMassSpeed A N J σ b r) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N)
    (hJ : 0 ≤ J) (h₀' : 64*(J+40) ≤ root N)
    (hg : 0 < x.2.1) (hg₁ : x.2.1 ≤ 1)
    (hr : Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (a₀*A)))
    (hsafe : ∀ l ≤ s.grid.firstFace (-β*A),
        (ν₀).real (d.room.self_of_nhds.safe l)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hcheck : FlatBoard.TerminalCheck W φ m B A)
    (hstrip : let e := arcDirection b r v (σ • L)
              let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
              let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
              e ≠ 0 → ‖((0,e,0):Input)‖ ≤ Real.exp (7*A) * duoScale N σ → |a| ≤ duoScale N σ →
              b'.LocalWindow X (0,e,0) a N (duoScale N σ) c F) :
    FlatBoard.TerminalGoal d.room.self_of_nhds (arcDirection b r v (σ • L)) N σ c F a₀ := by
  obtain ⟨hH,hv,_,hf⟩ := macro_velocity d.fit b'.grid.fit hm hσ hL hl hJ h₀' hg hg₁
  rw [Gauge.reading_forward (b'.grid.fit.pos (Nat.zero_le _)) hg] at hv
  by_cases he : arcDirection b r v (σ • L) = 0
  · rw [he]
    constructor
    · intro l _ hl y hy _
      exact d.terminal_null hl hy (hσ.le.trans hH)
    intro l _ hl
    exact d.flat_zero hl hσ.le _ _
  have hx : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  exact b'.finish_local hβ d.fit.positive.le d.fit.low hσ.le hH hx hv (hf he)
    hr hsafe hcheck (hstrip he (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)) ((hf he).trans hH))

/-- Heat windows on a compensated physical trajectory. The global hypotheses on
the sensor list do not involve the particular trajectory or its tangent. -/
theorem SensorSetup.pulse_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀),
      (let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
       let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 Y
       e ≠ 0 → p.Pulsed Y (0,e,0) a N H ε) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ := by
  obtain ⟨c,hc,he⟩ := h.compensated hcover hsc hB family hnorm hT hh hδ hβ hg hd
  obtain ⟨P₀⟩ := Room.lens_charges q
  let D := 163850*focusRatio m
  have hD₀ : 0 < D := by
    have := (focusRatio_ge m).1
    unfold D
    positivity
  have hβ' := q.beta
  have hκ := P₀.hκ
  refine ⟨P₀.κ/12000,min c (min (P₀.κ/6000) (min (β/32) (β/128/D))),by positivity,by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [he,FlatBoard.local_window W φ m hd hB family hnorm hT hh hδ hβ P₀,
    FlatBoard.restore_four W φ m hd hB family hnorm hT hh hδ hβ,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT h.half hsc)]
    with R he hw h₄ hs
  filter_upwards [he,hw,h₄,ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J he hw h₄ hs hJ
  intro θ M hθ ht'
  obtain ⟨F,hF,hpass⟩ := he θ M hθ ht'
  refine ⟨max F 160,le_max_right _ _,?_⟩
  intro C f d₀ hC hf hf' hd₀
  have hf₁ := hf'.trans (min_le_left _ _)
  have hf₂ := hf'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf₃ : f*D ≤ β/128 := (le_div_iff₀ hD₀).mp (hf'.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hd₁ := (le_max_left _ _).trans hd₀
  have hd₂ := (le_max_right _ _).trans hd₀
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hs.and
    (FlatBoard.terminal_checks W φ m B hnorm (by linarith only [hh])))
  filter_upwards [hpass C f hC hf,hw hθ (ht'.trans (by norm_num)),h₄,flat_growth hf,
    eventually_ge_atTop S,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N he hw' h₄ hr' hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X H hD hrun D₀ p hprice
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A x) P (-A/100) (2*R) := by
    apply (s.through s x le_rfl rfl hcut).mpr
    exact fun i hi t ht₀ ht₁ => hrun i hi t ht₀ (ht₁.trans hcut.le)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨h₁,h₃⟩ := hS A (hA.trans d.fit.low)
  obtain ⟨hlive,hswap⟩ := he d hsig hline hP hr hg hq (L:=L) (v:=v) hσ hm hL hl hD hroll
  have hH := (macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw).1
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hgoal : FlatBoard.TerminalGoal d.room.self_of_nhds e N σ f d₀ f := by
    refine d.local_arc p hβ hσ hm (L:=L) hL (v:=v) hl hJ h₂ hg hw
      (hr' d.fit.low hσ.le) (h₁ d.room.self_of_nhds hs' hrun) h₃ ?_
    intro ee Y a he' hv ha
    exact hw' p (fun _ hl => hsig.mask hl) hs' hrun d.fit.low d.fit.high
      (hσ.trans_le hH) hd₂ hf hf₂ hf₃ hs₀ hv ha
      (h₄ p (fun _ hl => hsig.mask hl) hs' hrun d.fit.low (hσ.trans_le hH) hs₀ hv ha (hprice he'))
  obtain ⟨hp,hq'⟩ := d.join_compensated (e:=e) (N:=N) (σ:=σ) (c:=f) (F:=d₀) hβ
    ⟨by
      intro l hl hl' y hy hy'
      obtain ⟨Γ,I,hΓ,n,a,q,hq⟩ := hlive l hl hl' hy hy'
      exact ⟨Γ,I,hΓ,n,a,q,fun z => (hq z).weaken d.fit.positive.le hf₁ hd₁
        (by linarith only [hd₂])⟩,hswap⟩ hgoal
  refine ⟨fun n hn hn' _ ht ht' => hp n hn hn'.le ht ht',?_⟩
  intro n hn hn'
  obtain ⟨Γ,I,hΓ,k,a,t,hoff,ht,h₁⟩ := hq' n hn hn'
  have hd' : 0 ≤ d₀ := (by norm_num : (0:ℝ) ≤ 160).trans ((le_max_right _ _).trans hd₀)
  exact ⟨Γ,I,hΓ,k,a,t,hoff,ht.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd' s.pos.le)) hσ.le),h₁⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
