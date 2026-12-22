import Critical.SpatialRestartOrbitFrostRows
import Critical.SpatialRestartOrbitFrostMix
import Critical.SpatialRestartOrbitFrostBandCost
import Critical.SpatialRestartOrbitFrostParticle
import Critical.SpatialRestartMacroImport
import Critical.SpatialRestartSlabChanges
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostLevelsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitFrostLevelsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostLevelsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


theorem frost_level_price {ξ : ℝ} (hξ : 0 < ξ) (a : FrostLensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t : ℝ}, N ≤ A → 0 ≤ H → 0 < S →
      S ≤ Real.exp t^2 → Real.exp t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      Real.exp t^2/S ≤ N^(ξ/20) →
      liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
        frostReadCost a S t (Real.sqrt (N^ξ)*H) ≤
          N^ξ*H/(radiusTime t)^3/8 := by
  let L := a.L^2*radialCost a.hκ
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (frost_error_small a c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (show 0<ξ/4 by positivity)).eventually
      (eventually_ge_atTop (16*L))]
    with N hn hn' hr he A H S t hA hH hS ht hu hSt hEq
  have ha := hn'.trans hA
  have hp := Real.exp_pos t
  have hc := h₀' A (hn.trans hA) (N:=1) (g:=1) (R:=0) (ρ:=0) (F:=0) le_rfl
    ha (by rw [one_mul]; exact ha) hH hS ht (pow_le_one₀ hp.le hu) hSt
  have hm : Cubic.Warm.loss 1 0 0 (Real.exp t^2) 0 ≤ 2 := by
    simp only [Cubic.Warm.loss,Real.rpow_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
    linarith only [Real.exp_le_one_iff.mpr (show -(300*(1:ℝ)) ≤ 0 by norm_num)]
  have hn₀ := zero_lt_one.trans_le hn'
  have hg : (L*(Real.exp t^2/S)^5) * Real.sqrt (N^ξ) ≤ N^ξ/16 := by
    have hu := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (Real.exp t^2/S)^5 * Real.sqrt (N^ξ) by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hEq 5)
      (Real.sqrt_nonneg (N^ξ))
    have h₂ := hu.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [←Real.rpow_mul_natCast hn₀.le,Real.sqrt_eq_rpow,←Real.rpow_mul hn₀.le,
      ←Real.rpow_add hn₀,←Real.rpow_add hn₀,
      show ξ/4 + (ξ/20*((5:ℕ):ℝ)+ξ*(1/2)) = ξ by norm_num;ring] at h₂
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn₀.le]
    linarith only [h₂]
  have hb : frostReadCost a S t (Real.sqrt (N^ξ)*H) =
      (L*(Real.exp t^2/S)^5) * Real.sqrt (N^ξ)*H/(Real.exp t^2)^3 := by
    unfold frostReadCost L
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
  let B := N^ξ*H/(Real.exp t^2)^3
  have hB : 0 ≤ B := (show 0 ≤ H/(Real.exp t^2)^3 by positivity).trans hj
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 2))) hi).trans ?_
  rw [show N^ξ/16*H/(Real.exp t^2)^3 = B/16 by unfold B; ring]
  change B/128*2+B/16 ≤ B/8
  linarith only [hB]

theorem frost_level_scale {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1) (h : s.Room w) (r : s.Shot y) (hn : 2 ≤ N)
    (hA : N ≤ A) (hA' : A ≤ 2*N) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hu : y ≤ t-4) (hlag : t-y ≤ ξ/80*Real.log A) :
    let S := (h.contact r.bound r.arc).S
    128*S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ N^(ξ/20:ℝ) ∧
    s.grid.firstFace y ≤ l ∧ s.grid.t l ≤ A^(2*1)*s.grid.t (s.grid.firstFace y) := by
  intro S
  have hs : S = Real.exp y^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hS : 0 < S := (h.contact r.bound r.arc).positive
  have hN : 1 ≤ N := by linarith
  have ha := hN.trans hA
  have hu' : Real.exp t^2 = Real.exp (2*(t-y))*S := by
    rw [hs,show 2*(t-y) = ((2:ℕ):ℝ)*(t-y) by norm_num,Real.exp_nat_mul,←mul_pow,←Real.exp_add]
    ring_nf
  have hh : Real.exp (2*(t-y)) ≤ N^(ξ/20:ℝ) := by
    refine le_trans (b:=A^(ξ/40:ℝ)) ?_ ?_
    · rw [Real.rpow_def_of_pos s.pos,Real.exp_le_exp]
      linarith only [hlag]
    have hN' := zero_le_one.trans hN
    refine (Real.rpow_le_rpow s.pos.le (show A ≤ N^2 by nlinarith only [hn,hA']) (by positivity :
      (0:ℝ) ≤ ξ/40)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hN']
    congr 1
    norm_num
    ring
  have hh' : Real.exp (2*(t-y)) ≤ A :=
    hh.trans ((Real.rpow_le_self_of_one_le hN (by linarith only [hu₀])).trans hA)
  have ht₀ := (s.grid.onArc hl.le ht).before
  have hp := (s.grid.onArc r.bound r.arc).after
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  change S ≤ (1+10*q.setup.δ/2) * s.grid.t (s.grid.firstFace y) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  rw [hu',mul_div_cancel_right₀ _ hS.ne']
  refine ⟨mul_le_mul_of_nonneg_right ?_ hS.le,hh,
    s.grid.first_le ((show y ≤ t by linarith only [hu]).trans ht.2),?_⟩
  · have hx : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have hh : 16 ≤ Real.exp (t-y) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 4
      rw [←Real.exp_nat_mul] at hh
      norm_num at hh
      exact hh.trans (Real.exp_le_exp.mpr (by linarith only [hu]))
    rw [two_mul,Real.exp_add]
    nlinarith only [hh]
  rw [hu'] at ht₀
  rw [show 2*1 = (2:ℕ) by decide,sq,mul_assoc]
  exact ht₀.trans (mul_le_mul hh' (hp.trans (mul_le_mul_of_nonneg_right hm
    (s.grid.pos _).le)) hS.le s.pos.le)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitFrostSmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostSmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


def FrostNear (k : ℕ) (X : Column) (v : Input) (a N H t ξ : ℝ) : Prop :=
  ∃ y : ℝ, y ≤ t-4 ∧ t-y ≤ ξ/80*Real.log A ∧ ∃ r : s.Shot y, ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace y))) 128
    (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p)
    (Real.sqrt (N^ξ)*H)

variable {b}

theorem frost_small {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (a₀ : FrostLensCharges q) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → A ≤ 2*N → 0 < H →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → h.Activation l (Real.exp (-β*A)) →
      b.FrostNear k X v a N H t ξ →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 4 V (N^ξ*H/(radiusTime t)^3/4) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 1))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/β),
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    eventually_ge_atTop (2048/β),frost_level_price hξ a₀ c]
    with N hn₀ hn hN hD hπ h₂ hc A H w s h θ D₀ b hs hn' hu hH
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
  obtain ⟨y,hy₁,hy₂,r,hrow'⟩ := hrow
  obtain ⟨hb,hb',hi,hgap⟩ := frost_level_scale hξ hu₀ h r (by linarith only [hn])
    hn' hu hl ht hy₁ hy₂
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-y))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  have hY : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (h.safe (s.grid.firstFace y))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive (Real.sqrt (N^ξ)*H) :=
    ⟨b.earlier_measured k X v a r,by positivity,hrow'⟩
  have h₄ := hv.frost_short hd hs r hi hl ht hr hβ hsmall a₀ hb hY p (hp.trans hd')
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : h.safe l ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace y) l p.1 t :=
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostBandEventsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance frostBandEventsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostBandEventsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_band_time (h : s.Room w) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hn : 128 ≤ A) (r : s.Shot y) (hy : y ∈ Icc (t-33*Real.log A) (t-32*Real.log A)) :
    let S := (h.contact r.bound r.arc).S
    (head₁) ≤ l ∧ s.grid.t l ≤ A^68*s.grid.t (head₁) ∧
    A^32*Real.exp y ≤ Real.exp t ∧ 128*S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ A^66 := by
  intro S
  have ha : 1 ≤ A := by linarith only [s.large]
  have hs : y ≤ t := hy.2.trans (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg ha)))
  have he (n : ℕ) : A^n*Real.exp y = Real.exp (n*Real.log A+y) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log s.pos]
  have he₁ : A^32*Real.exp y ≤ Real.exp t := by
    rw [he,Real.exp_le_exp]
    norm_num
    linarith only [hy.2]
  have he₂ : Real.exp t ≤ A^33*Real.exp y := by
    rw [he,Real.exp_le_exp]
    norm_num
    linarith only [hy.1]
  have hS : S = Real.exp y^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hh : Real.exp t^2 ≤ A^66*S := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le he₂ 2).trans_eq ?_
    rw [hS,mul_pow,←pow_mul]
  have ht₀ := (s.grid.onArc hl.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have hp := (s.grid.onArc r.bound r.arc).after
  change S ≤ (1+10*q.setup.δ/2) * s.grid.t (head₁) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  refine ⟨s.grid.first_le (hs.trans ht.2),?_,he₁,?_,
    (div_le_iff₀ (h.contact r.bound r.arc).positive).mpr hh⟩
  · refine (ht₀.trans hh).trans ((mul_le_mul_of_nonneg_left hp (pow_nonneg s.pos.le 66)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
    exact (mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le 66)).trans
      ((pow_succ A 66).symm.le.trans (pow_le_pow_right₀ ha (by decide)))
  have hu : 16 ≤ A^32 := (show 16 ≤ A by linarith only [hn]).trans
    (le_self_pow₀ ha (by decide : (32:ℕ) ≠ 0))
  refine (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 16^2) (h.contact r.bound r.arc).positive.le).trans ?_
  change 16^2*S ≤ _
  rw [hS,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hu
    (Real.exp_pos _).le).trans he₁) _

theorem frost_band_quiet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : FrostLensCharges q) (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {H Y : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      A ≤ -w.1 → 0 < H → H ≤ Y →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      ∀ {y : ℝ}, y ∈ Icc (t-33*Real.log A) (t-32*Real.log A) → ∀ r : s.Shot y,
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace y)))
        (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
      let Q := terminalCalm h (s.grid.firstFace y) l p.1 t
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      let S := (h.contact r.bound r.arc).S
      let B₀ := frostTransfer a₀ A c H S t Y R
      S⁻¹ ≤ Real.exp A^6 ∧ S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ A^66 ∧
      (R/240 ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
      (80*(A^(θ/2:ℝ))*Real.exp t ≤ R →
        Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
          (2*B₀)) := by
  have he := tendsto_rpow_atTop (half_pos hθ)
  filter_upwards [terminal_log,
    frost_test q Ω a₀ c D,switch_ready W φ m B,
    eventually_ge_atTop (128:ℝ),eventually_ge_atTop (1/β),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    he.eventually (eventually_ge_atTop (2*φ.radius)),
    he.eventually (eventually_ge_atTop m.d.φ.radius)]
    with A hlog h₀' h₁' hn hN ha hD hπ hφ hm H Y w s h D₀ b hs hw hH hY
      k X v a hv l hl t ht hy hk y hy' r hrow p hp R hz Q V S B₀
  obtain ⟨hi,_,hlag,hf,hb'⟩ := frost_band_time h hl ht hn r hy'
  have hr := h₁' s
  have hβ : 1/β ≤ Real.exp A := hN.trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha' := s.pos
  have hA' : 1 ≤ A := by linarith only [hn]
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right hD ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA' (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp hπ
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-y))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start

  have hv' := h₀' b hr r hv hH hY hrow
    (by linarith only [hy.2,hy'.2,Real.log_nonneg hA']) hlag hz.1 hz.2
  refine ⟨hs₀,by unfold S; linarith only [hf,(h.contact r.bound r.arc).positive],hb',?_,?_⟩
  · intro hx
    exact b.frost_remote hd hs r hi hl ht hv hH hr hβ hsmall a₀ hf hv' p (hp.trans hd') hx
  intro hu
  have hR' : R ≤ A^3*Real.exp t := by linarith only [Real.exp_pos t,hz.1,hz.2,hd']
  have f := b.terminal_past hlog hl ht hy.1
  have hfr := s.grid.first_le (hy'.2.trans f.arc.2)
  have he' := b.terminal_agree hd hs k X v a hw hl ht hk hθ hφ hm ha hu p.1 f hR'
  have sub {z : ℕ → Ω} (hz : Rest h (s.grid.firstFace y) l p.1 (A^3*Real.exp t) z) :
      Rest h (s.grid.firstFace (t-32*Real.log A)) l p.1 (A^3*Real.exp t) z :=
    fun j hj => hz j (Finset.mem_Ico.mpr
      ⟨hfr.trans (Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2⟩)
  exact (b.frost_mix hd hs r hi hl ht hw hk hθ hφ hm ha hu hv hH hr hβ hsmall a₀ hf hv' p
    (hp.trans hd') (he'.mono fun _ hz h₁ h₂ f h' => (hz h₁.1 h₂.1 (sub h₁.2) (sub h₂.2) f h').1)).2

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostBandUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance frostBandUseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostBandUseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

theorem frost_bands (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : FrostLensCharges q) (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {H Y ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      A ≤ -w.1 → 0 < H → H ≤ Y → 0 ≤ ρ → ρ ≤ a₀.κ/3000 → ρ*D ≤ β/128 →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      h.Activation l (Real.exp (-β*A)) → ∀ {y : ℝ}, y ∈ Icc (t-33*Real.log A) (t-32*Real.log A) → ∀ r : s.Shot y,
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace y)))
        (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
      let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
      let S := h.safe l
      let B₀ := frostBand A Y ρ R t
      Capped ((ν₀).restrict S) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
        (R/240 ≤ dist p.1 p.2 → Capped ((ν₀).restrict S) 4 V (B₀+B₀)) ∧
        (80*(A^(θ/2:ℝ))*Real.exp t ≤ R →
          Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4 (fun z => V z.1 - V z.2)
            (2*B₀ + 2*B₀)) := by
  filter_upwards [frost_band_quiet W φ m B hd a₀ hθ c D,
    Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 34,frost_band_price a₀ c D,
    eventually_ge_atTop (128:ℝ)] with A hf hh hc ha H Y ρ w s h D₀ b hs hw hH hY hρ hκ hb
    k X v a hv l hl t ht hy hk hact y hy' r hrow p hp R hz V S B₀ h₈
  have ha' := s.pos
  have hq := q.beta
  obtain ⟨_,hgap,_⟩ := frost_band_time h hl ht ha r hy'
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : S ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace y) l p.1 t :=
    fun z hz => ⟨hz.1,h₀'' z hz.2⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf b hs hw hH hY hv hl ht hy hk hy' r hrow p hp R hz
  have hm : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq])
  obtain ⟨hcost,hdec⟩ := hc hH.le hY (h.contact r.bound r.arc).positive h₂ hm h₁ h₃
    ((Real.exp_pos _).le.trans hz.1) hz.2 hρ hκ hb
  have he : (ν₀).real E ≤ Real.exp (-(β*A/4)) :=
    (le_mul_of_one_le_left measureReal_nonneg one_le_two).trans hp'
  constructor
  · intro hx
    exact Twin.restored (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub he
      ((h₄ hx).mono hcost) hdec
  intro hu
  refine Twin.restored_pair (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub hp'
    ((h₅ hu).mono (mul_le_mul_of_nonneg_left hcost zero_le_two)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hdec zero_le_two

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostPortInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source


variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}

structure FrostPort (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ : ℝ) : Prop where
  size : ∀ x : UnitTorus, ‖Shot.frostPulse (h.contact hj hy) x‖ ≤ Real.exp A^13
  bounded : ∀ z x, let p := h.contact hj hy
    ‖p.G z (Shot.frostPulse p x)‖ ≤ Real.exp A^7
  tail : ∀ z x, let p := h.contact hj hy
    ∃ u : UnitTorusDomain, Screen.Supported u (testing (saved (s:=s) j) x) ∧
      ‖p.G z (Shot.frostPulse p x) - (u:H)‖ ≤ Real.exp A^7*Real.exp (-(γ*A^2))

theorem open_frost_port (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j), Board.ReadySwitch s →
      Alarm.Thermal.Slender y → h.FrostPort hj hy γ := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.frost_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ/2,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ _ P W φ B m s w h j hj y hy hr' hπ
  let r := Real.exp y
  let p := h.contact hj hy
  have hr : 0 < r := Real.exp_pos _
  have hs : p.S = r^2 := by
    change time (-y) = r^2
    rw [time,neg_neg]
  have ht : 0 < r^2/512 := by positivity
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by
    rw [inv_pow]
    exact (hr'.2.2 h hj hy).start
  have h₁ : C*r⁻¹^4 ≤ Real.exp A^13 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)
  have h₂ : C*r⁻¹^2 ≤ Real.exp A^7 :=
    (mul_le_mul ha hn (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hf (x) : Shot.frostPulse p x =
      ((p.base⁻¹:ℝ):ℂ) • physicalHeatVector ht x := by
    unfold Shot.frostPulse
    apply congrArg ((fun u : UnitTorusL2 => ((p.base⁻¹:ℝ):ℂ) • u))
    congr 2
  have hm (z : ℕ → Ω) :=
    let b := p.medium h.cube z rfl hs
    let hb : Decay.Prepared b.U r heatCost := h.prior_prepared hj hy hr hs z
    h₀ hr hπ.1 hπ.2 ht rfl h.cube b hb p.base_pos (hs.symm.trans_le
      (Reading.base_lower p (hs.trans_le (pow_le_one₀ hr.le hπ.1))))
  constructor
  · intro x
    rw [hf]
    exact (hm (fun _ => Classical.arbitrary Ω) x).1.trans h₁
  · intro z x p'
    dsimp only [p']
    rw [hf]
    exact (hm z x).2.1.trans h₂
  · intro z x p'
    dsimp only [p']
    rw [hf]
    obtain ⟨u,hu,hx⟩ := (hm z x).2.2 (A^2/2) (by positivity)
    have h₃ : r^2 ≤ 4*s.grid.t j :=
      hs.symm.le.trans ((s.grid.onArc hj hy).after.trans (mul_le_mul_of_nonneg_right
        (by linarith only [q.setup.small]) (s.grid.pos _).le))
    have h₄ : A^2/2*r ≤ saved (s:=s) j := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt (by positivity) (s.grid.pos _).le |>.mpr
        (by nlinarith only [h₃])) (sq_nonneg _)
    refine ⟨u,?_,hx.trans (mul_le_mul h₂ ?_ (Real.exp_pos _).le (by positivity))⟩
    · filter_upwards [hu] with z hz
      exact fun he => hz fun hv => he ((Metric.closedBall_subset_closedBall h₄) hv)
    · exact le_of_eq (congrArg Real.exp (by ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostInsertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance frostInsertSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostInsertBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)
def frostGate (q : Plan β) (A S : ℝ) (o : ℕ) :=
  (frostConst/β)*(frostConst/β+1)*q.setup.M*A^o / S^3

theorem frostGate_nn (q : Plan β) (ha : 0 ≤ A) {S : ℝ} (hs : 0 ≤ S) (o : ℕ) :
    0 ≤ frostGate q A S o := by
  have hh := frost_const_nonneg
  have hb := q.beta
  have hm := q.setup.nonneg
  unfold frostGate
  positivity

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_released (q : Plan β) (d : Contact (ℕ → Ω) β) (hd : d.S ≤ 1) (z : ℕ → Ω)
    (x : UnitTorus) : ‖d.G z (frostPulse d x)‖ ≤ (frostConst/β)/d.S := by
  have hl := d.positive
  have hb := q.beta
  have h₀ := frost_particle_bound d hd x
  rw [frostParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h₀
  have hu : ‖frostPulse d x‖ ≤ frostConst / d.S^2 :=
    (le_div_iff₀ (sq_pos_of_pos hl)).mpr (by rwa [mul_comm])
  exact ((d.G z).le_of_opNorm_le (d.solve z).choose_spec.2 _).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp; ring))

variable {o : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_gate_tail (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : h.FrostPort hl ht γ) (he : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (U V : Z₀ → Op) (z : Z₀) (p : Ends) (hh : 0 ≤ H)
    (hV : ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) p.2) →
      ‖(V z-U z) (f:H₀)‖ ≤ q.setup.M*A^o / radiusTime t*H*‖(f:H₀)‖) :
    let a := h.contact hl ht
    ‖frostChange a U V p z‖ ≤ frostGate q A (radiusTime t) o * H +
      gateError A γ * ‖V z-U z‖ := by
  intro a
  let S := radiusTime t
  let κ := frostConst/β
  let f := fun x => a.G z (Shot.frostPulse a x)
  have hS : a.S = S := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hs : 0 < S := Alarm.Mass.pos t
  have h1 : S ≤ 1 := hS.symm.le.trans (h.observation_time hl ht)
  have hh' (x : UnitTorus) : ‖f x‖ ≤ κ/S := by
    rw [← hS]
    exact frost_released q a (h.observation_time hl ht) z x
  have hk : 0 ≤ κ/S := (norm_nonneg _).trans (hh' p.1)
  obtain ⟨u,hu,hu'⟩ := hp.tail z p.2
  have hn : ‖(u:H₀)‖ ≤ (κ+1)/S := by
    rw [add_div]
    have hb : ‖(u:H₀)‖ ≤ ‖(u:H₀)-f p.2‖ + ‖f p.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((u:H₀)-f p.2) (f p.2)
    refine hb.trans ?_
    rw [norm_sub_rev,add_comm]
    exact add_le_add (hh' _) ((hu'.trans he).trans (one_le_div hs |>.mpr h1))
  have hd := (hV u hu).trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (div_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le _)) hs.le) hh))
  have hr := ((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))
  change ‖⟪f p.1,(V z-U z) (f p.2)⟫_ℂ‖ ≤ _
  rw [← sub_add_cancel (f p.2) (u:H₀),map_add,inner_add_right]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  exact add_le_add ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hh' _) hd (norm_nonneg _) hk).trans_eq (by
      change κ/S*(q.setup.M*A^o/S*H*((κ+1)/S)) = κ*(κ+1)*q.setup.M*A^o/S^3*H
      ring))) ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hp.bounded z p.1) hr (norm_nonneg _) (by positivity)).trans_eq (by
      unfold gateError;ring)))

variable {b} {E : Set (ℕ → Ω)}

theorem EarlierSize.frost_insertions (hE : b.EarlierSize k X v a H c)
    (hd : CommonDecision h) (hd' : DecisionJets W φ m B)
    (hr : RateProbes s K) (hk : k = 0 ∨ (level) k ≤ i)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hi : i < l)
    (hu : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1)) (hL : 0 ≤ L)
    (he : MeasurableSet E) (he' : E ⊆ h.safe l) (p : Ends)
    (hp : h.FrostPort hl.le ht γ) (he₀ : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (hg : ∀ j ∈ Finset.Ico i l, ∀ y, Capped ((ν₀).restrict E) 128
      (fun z => h.frozenVectorRate j z v (b.earlierJet k X v a j z) y) L) :
    Capped ((ν₀).restrict E) 16
      (frostChange (h.contact hl.le ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (frostGate q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hS := (s.grid.onArc hl.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hS
  rw [RealAxis.HeatSymbol.time,neg_neg] at hS
  have htime : radiusTime t ≤ s.grid.t (l+1) := by
    have hh : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  let Q := fun j z => h.frozenRate j z v (b.earlierJet k X v a j z)
  have he₁ (j) (hj : j ∈ Finset.Ico i l) := vector_payment ((Finset.mem_Ico.mp hj).2.trans hl)
    hd hr (he'.trans (Shot.later_safe h (Finset.mem_Ico.mp hj).2.le)) p.2
    (by unfold gateWidth; positivity : 0 ≤ gateWidth A o) hL (hg j hj)
  obtain ⟨Y,hY,hY',h'⟩ := panel_updates Q he₁ ha (Alarm.Mass.pos t) hS hl.le (htime.trans hu) hL
  obtain ⟨U,hU,hU'⟩ := ((hE.2 l hl.le).sub (hE.2 i (hi.trans hl).le) (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hY'.scale (frostGate q A (radiusTime t) o)
  have hC := hU.scale (gateError A γ)
  rw [Real.norm_of_nonneg (frostGate_nn _ s.pos.le (Alarm.Mass.pos t).le _)] at hB
  rw [Real.norm_of_nonneg (gateError_nonneg _ _),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  suffices hh : Capped ((ν₀).restrict E) 128
      (frostChange (h.contact hl.le ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (frostGate q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) by
    refine ((release_early hh he (by decide : 16 ≤ 128)).mono_measure
      Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem he] with z hz
    rw [Set.indicator_of_mem hz]
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hV := b.terminal_follows hd' (hd.jet v) X a hl.le hk
  filter_upwards [hU',ae_mono (Measure.restrict_mono he' le_rfl) hV] with z hz hz'
  refine (frost_gate_tail hl.le ht hp he₀ _ _ z p (o:=o) (hY z) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (gateError_nonneg _ _)))
  intro u hu
  have heq : b.earlierJet k X v a l z-b.earlierJet k X v a i z =
      ∑ j ∈ Finset.Ico i l, s.update j (Q j z) := by
    rw [←Finset.sum_Ico_sub (fun j => b.earlierJet k X v a j z) hi.le]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    have ht' := hz' j hj
    dsimp only at ht'
    rw [ht',add_sub_cancel_left]
  rw [heq]
  exact h' z u hu

theorem frost_gate_local (m : Method q.setup) (o : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, ∀ {S H : ℝ}, 0 < S → 0 ≤ H →
      frostGate q A S o * (q.setup.loss.K*A*
        (sensorBudget m (gateWidth A o)*(Real.exp (b*A)*H))) ≤ Real.exp (2*b*A)*H/S^3/4 := by
  let c : ℝ := ((frostConst/β)*(frostConst/β+1)*q.setup.M)*q.setup.loss.K*sensorBudget m 2
  let k := (o+1)+((o+2)*4)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul c
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with A ha he S H hS hH
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  have hk := q.setup.loss.pos
  have hp := frostGate_nn q (by positivity : 0 ≤ A) hS.le o
  calc
    _ ≤ frostGate q A S o * (q.setup.loss.K*A*
        ((sensorBudget m 2*A^((o+2)*4))*(Real.exp (b*A)*H))) := by
      gcongr; exact gate_poly m o ha
    _ = c*A^k*Real.exp (b*A)*H/S^3 := by
      unfold k
      rw [pow_add _ (o+1) ((o+2)*4),pow_succ _ o]
      unfold c frostGate
      ring
    _ ≤ (1/4*Real.exp (b*A))*Real.exp (b*A)*H/S^3 := by gcongr
    _ = _ := by
      rw [mul_assoc (1/4:ℝ),← Real.exp_add,show b*A+b*A = 2*b*A by ring]
      ring

theorem frost_gate_costs (m : Method q.setup) (o : ℕ) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1 ∧
      ∀ {S H : ℝ}, 0 < S → S ≤ 1 → 0 ≤ H →
        frostGate q A S o * (q.setup.loss.K*A*
          (sensorBudget m (gateWidth A o)*(Real.exp (b*A)*H))) +
        gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (2*b*A)*H/S^3/2 := by
  filter_upwards [frost_gate_local m o hb,eventually_ge_atTop ((14+c)/γ),
    eventually_ge_atTop (7/γ),eventually_ge_atTop (8/b),eventually_ge_atTop (1:ℝ)]
    with A hl hk he ha h₀
  have hn₀ : 0 ≤ A := by linarith
  constructor
  · rw [←Real.exp_nat_mul,←Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he) hn₀]
  intro S H hs hs' hh
  have h₁ : gateError A γ * Real.exp (c*A) ≤ 1 := by
    rw [gateError,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) hn₀]
  have h₂ : gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (2*b*A)*H/S^3/4 := by
    have hu : 16 ≤ Real.exp (2*b*A) := by linarith only [Real.add_one_le_exp (2*b*A),(div_le_iff₀ hb).mp ha]
    have hv := (mul_le_mul_of_nonneg_right hu hh).trans (le_div_self
      (by positivity : 0 ≤ Real.exp (2*b*A)*H) (by positivity) (pow_le_one₀ hs.le hs' (n:=3)))
    linarith only [hv,mul_le_mul_of_nonneg_right h₁ hh]
  linarith only [hl hs hh,h₂]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostGuardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 220000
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
local instance orbitInsertionsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitInsertionsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

section
local notation "η₁" => (1/100000000 : ℝ)

variable {b}

theorem EarlierSize.frost_full (hE : b.EarlierSize k X v a H c)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hr : ReadySwitch s)
    (hβ : 1/β ≤ Real.exp A) (hf : h.FrostPort hl ht γ) (p : Ends) :
    Capped (ν₀) 128 (h.frostLive hl ht v ((b.terminalMotion k X).response l) a p)
      (24*Real.exp A^28*(3*Real.exp (c*A)*H)) := by
  let r := h.contact hl ht
  obtain ⟨Y,hY,hy⟩ := hE.total hl
  have hh : r.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h hl ht).start
  refine hY.capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hY
  have hu : ‖r.G z‖ ≤ Real.exp A :=
    (r.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hl ht) q.beta.le).trans hβ)
  have h₂ := (Shot.marked_price r z v.2.1 (b.earlierJet k X v a l z)
      (Real.one_le_exp_iff.mpr s.pos.le) hu ((hr.2.2 h hl ht).bare z) hh).trans
    (mul_le_mul_of_nonneg_left (hY.trans (le_abs_self _)) (by positivity))
  rw [Room.frostLive,norm_neg]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
    (((Shot.markedLeg r z v.2.1 (b.earlierJet k X v a l z)).le_of_opNorm_le h₂ _).trans
      (mul_le_mul_of_nonneg_left (hf.size p.2) (by positivity))) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [Real.norm_eq_abs]; ring))

end

theorem frost_aligned_changes (q : Plan β) (m : Method q.setup) (n : ℕ) (ε : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ A in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l o : ℕ} {X : Column} {v : Input} {a N H t D : ℝ},
      1 ≤ N → N ≤ A → 0 ≤ H → b.EarlierSize k X v a H (2*historyExponent m+60) →
      b.AlignedReadings k X v a N H ε t D →
      ReadySwitch s → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l), h.FrostPort hl.le ht γ →
      l ≤ o → (thermalRange n:ℝ) ≤ D → (∀ j < l, s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (j+1) → b.Spaced t D n j) →
      (k=0 ∨ (fun i => s.grid.firstFace (b.grid.atTime i)) k ≤ s.grid.firstFace (t-D*Real.log A)) →
      DecisionJets W φ m B → CommonDecision h →
      ∀ {K K' δ C M κ : ℝ} {l₀ : ℕ}, RateProbes s K' → 0 ≤ δ →
      FrozenWindow s (thermalSpan n) n 1 K (heatReserve m) C δ M κ l₀ →
      ∀ {E : Set (ℕ → Ω)}, MeasurableSet E → E ⊆ h.safe l →
      (∀ z ∈ E, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) →
      ∀ (p : Ends) i, i < l → 128*s.grid.t (i+1) ≤ radiusTime t →
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict E) 16 (frostChange (h.contact hl.le ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
          ((Real.exp (2*g*A)*H)/radiusTime t^3) := by
  filter_upwards [terminal_lift hg n ε, panel_exp_cost q, frost_gate_costs m (panelPower n)
    hγ (2*historyExponent m+60) hg,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))]
    with A ha hu hc hβ
  intro Ω _ _ _ P W φ θ B D₀ w s h b k l o X v a N H t D hn hn' hH hE hP hr hl ht
    hp hlo hD hs hk hd hc' K K' δ C M κ l₀ hpr he hF E hm hs' hnear p i hi htime hR
  have h₀ := h.observation_time hl.le ht
  change RealAxis.HeatSymbol.time (-t) ≤ 1 at h₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at h₀
  have hμ : ((Seed.product P : Measure (ℕ → Ω)).restrict E) ≤
      ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) := Measure.restrict_mono hs' le_rfl
  have hD' : (panelPower n:ℝ) ≤ D := (Nat.cast_le.mpr
    (Nat.le_add_right (panelPower n) (thermalSpan n))).trans hD
  have hi' := panel_log hl ht hi hD' hR (by linarith only [htime,s.grid.pos (i+1)])
  have hk' := hk.imp_right fun h' => h'.trans (s.grid.first_le hi'.1)
  have htpos := Alarm.Mass.pos t
  have hc₀ := hc.2 (Alarm.Mass.pos t) h₀ hH
  refine (hE.frost_insertions hc' hd hpr hk' hl ht hi hR (L:=Real.exp (g*A)*H) (by positivity) hm hs' p hp hc.1 ?_).mono
    (hc₀.trans (div_le_self (div_nonneg (mul_nonneg (Real.exp_pos _).le hH)
      (pow_nonneg htpos.le _)) (by norm_num)))
  intro j hj y
  have h₁ := Finset.mem_Ico.mp hj
  have h₂ := hR.trans (mul_le_mul_of_nonneg_left (s.grid.increasing (Nat.succ_le_succ h₁.1)
    (Nat.succ_le_of_lt (h₁.2.trans hl))) (pow_nonneg s.pos.le _))
  have hs₀ := hs j h₁.2 h₂
  have h₃ := hu hH (Nat.cast_nonneg s.grid.k) s.grid.count (terminal_reserve m)
  exact (hP.vector hE hd (hc'.jet v) hc'.face hr hβ hH hk hl ht hlo h₁.2 h₂ hD hs₀ he
    hF h₃ hμ ((ae_restrict_mem hm).mono fun z hz => panel_depth hc' z (hnear z hz)) y).mono
    (ha hn hn' hH)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
