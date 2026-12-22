import Critical.SpatialRestartOrbitFrostPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitFrostRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


def FrostOne (k : ℕ) (X : Column) (v : Input) (a N H t ξ : ℝ) : Prop :=
  ∀ r : s.Shot (t-4), ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (t-4)))) 128
    (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p)
    (Real.sqrt (N^ξ)*H)

variable {b}

theorem EarlierSize.frost_short (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (r : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : Alarm.Thermal.Slender t) {Y : ℝ} (a₀ : FrostLensCharges q)
    (hb : 128*(h.contact r.bound r.arc).S ≤ (Real.exp t)^2)
    (hrow : HeatRows ((ν₀).restrict (h.safe (head₁))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive Y)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2) :
    let Q := terminalCalm h (head₁) l p.1 t
    let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
    let S := (h.contact r.bound r.arc).S
    Capped ((ν₀).restrict Q) 4 V
      (liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε S ((Real.exp t)^2) + frostReadCost a₀ S t Y) := by
  intro Q V S
  let o := h.contact r.bound r.arc
  let a' := h.contact hl.le ht
  let f := frostExit a' o
  let g := b.earlierRead k X v a r (f p.1) (f p.2)
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hl.le _ _
  have hQ' : Q ⊆ h.safe (head₁) := fun _ hz => Shot.later_safe h hi hz.1
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : o.S ≤ a'.S := by unfold o; linarith only [ht₀,hb,(h.contact r.bound r.arc).positive]
  obtain ⟨hl₁,_⟩ := a₀.legs h r.bound hl.le r.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := hv.frost_approx hd hs r hr hβ hi hl.le ht p hxy hp.1 a₀.hD a₀.hγ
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
at other times are 128th moments four units earlier in logarithmic radius. -/
theorem frost_four {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (a₀ : FrostLensCharges q) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → 0 < H →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → h.Activation l (Real.exp (-β*A)) →
      b.FrostOne k X v a N H t ξ →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 4 V (N^ξ*H/(radiusTime t)^3/4) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 1))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (Real.exp 4^2),
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    eventually_ge_atTop (2048/β),frost_price hξ a₀ c]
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
  have r := b.frost_time (hn.trans hn') hl ht hy.1
  obtain ⟨hb,hb',hi,hgap⟩ := frost_scale h r (he.trans hn') hl ht
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-(t-4)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  have hY : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (h.safe (s.grid.firstFace (t-4)))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive (Real.sqrt (N^ξ)*H) :=
    ⟨b.earlier_measured k X v a r,by positivity,hrow r⟩
  have h₄ := hv.frost_short hd hs r hi hl ht hr hβ hsmall a₀ hb hY p (hp.trans hd')
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : h.safe l ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace (t-4)) l p.1 t :=
    fun z hz => ⟨hz.1,h₀'' z hz.2⟩
  have hS := (h.contact r.bound r.arc).positive
  have hcost := hc hn' hH.le hS (by linarith only [hb,hS]) hsmall.1 hs₀ hb'
  have hβ' : 2048 ≤ β*A := by linarith only [(div_le_iff₀ hq).mp (h₂.trans hn')]
  refine (Twin.restored (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub ?_
    (h₄.mono hcost) (frost_margin hξ hβ' hn₂ hH.le t)).mono (le_of_eq (by ring))
  exact (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hp'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

