import Critical.TangentDuoNear
import Critical.AnnulusFrozenExponent
import Critical.TangentDuoPanelGeometry
import Critical.AnnulusFrozenFill
import Critical.AnnulusEvenMany
import Critical.TangentDuoWide
import Critical.SpatialRestartMacroSensor
import Critical.TangentDuoRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Board
open Room
theorem terminal_higher (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (v : Input) {H : ℝ}, ‖v‖ ≤ Real.exp (7*A)*H →
        ∀ l ≤ s.grid.k, Even.Capped (ν₀) 256 (fun z => h.tangentJet l z v)
          (Real.exp ((Board.frozenExponent q m.H K)*A)*H) := by
  let c := allGain m K*q.setup.loss.K+10
  have hh := allGain_nn m K
  filter_upwards [Method.meshes hp q.setup,Room.weight_high (by decide : 0 < (256:ℕ)) W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A hlocal he hC
  intro s w h hw hl hg v H hv l hℓ
  have hr : RateProbes s K := by
    intro i hi y j
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ zero_lt_one y _) (hlocal s.grid i hi y j)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  let a := h
  have ha := he a hw hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+allGain m K)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.tangent_size hℓ hg hr z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+allGain m K)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*allGain m K) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  refine le_trans (b:=Real.exp (c*A)*‖v‖) ?_ ?_
  · unfold c
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg v)
    exact le_of_eq (by ring)
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
  rw [←mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hh
  unfold c
  rw [frozenExponent_eq]
  linarith only [s.pos,mul_nonneg (historyExponent_nonneg m) s.pos.le]


end Board
namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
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


def PanelWide (b : FlatBoard h θ D₀) (k : ℕ) (X : Column) (v : Input) (a H c : ℝ) : Prop :=
  ‖v‖ ≤ Real.exp (c*A)*H ∧ ∀ l ≤ s.grid.k, Capped ν₀ 256 (b.earlierJet k X v a l)
    (2*Real.exp (c*A)*H)

theorem panel_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {H : ℝ}, 0 ≤ H → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ k, b.PanelWide k X v (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
        H (Board.frozenExponent q m.H K) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,
    Board.terminal_higher W φ m B hp,annularGain_large 128,
    eventually_ge_atTop (4*φ.radius)]
    with A hc hjet hg hφ
  intro s x h θ D₀ b H hH h₁ X v hv ha k
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  let L := Real.exp ((Board.frozenExponent q m.H K)*A)*H
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hc' : historyExponent m + 39 ≤ Board.frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (Room.allGain_nn m K) q.setup.loss.pos.le]
  have hb : ‖v‖ ≤ L :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hc',historyExponent_nonneg m]) s.pos.le)) hH)
  refine ⟨hb,?_⟩
  intro l hl'
  let U := (b.terminalMotion k X).response l
  have hM := hjet h b.room (by change A/2 ≤ -(-A);linarith only [s.pos]) h₁ v hv l hl'
  have hU : Capped (ν₀) 256 (fun z => a • U z) L := by
    have hu := b.terminal_response_256 k X hl' (hc h heps _ _ hl') hg
    refine (hu.weighted hH ?_).mono ?_
    · filter_upwards with z
      rw [_root_.norm_smul a (U z),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    · rw [mul_comm H]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hc' s.pos.le)) hH
  have hcost : Capped (ν₀) 256 (h.correctedJet U a l v)
      (2*Real.exp ((Board.frozenExponent q m.H K)*A)*H) := by
    obtain ⟨Y,hY,hy⟩ := hM
    obtain ⟨Z,hZ,hz⟩ := hU
    refine ⟨_,(hY.add hZ (by decide)).mono (by change L+L ≤ _; unfold L; exact le_of_eq (by ring)),?_⟩
    filter_upwards [hy,hz] with z hY hZ
    have he (T : UnitTorusOperator) : (a:ℂ) • T = a • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    change ‖h.tangentJet l z v‖ ≤ Y z at hY
    change ‖a • U z‖ ≤ Z z at hZ
    simp only [Room.correctedJet,he]
    exact (norm_sub_le _ _).trans (add_le_add hY hZ)
  exact hcost


open Room Tangent.Even.Pieces
variable {a H : ℝ} {v : Input} {i : ℕ}

theorem PanelWide.envelope (hh : b.PanelWide k X v a H c)
    (hl : l < s.grid.k) (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Even.Bound ν₀ 256 Y (Real.exp ((c+10)*A)*H) ∧
      (∀ z, 0 ≤ Y z) ∧ ∀ᵐ z ∂ν₀, ∀ x : UnitTorus,
      ‖h.frozenVectorRate l z v (b.earlierJet k X v a l z) x‖ ≤ Y z := by
  have hc : 0 ≤ Real.exp (c*A)*H := (norm_nonneg v).trans hh.1
  obtain ⟨Y,hY,hy⟩ := hh.2 l hl.le
  have hY := hY.mono (show 2*Real.exp (c*A)*H ≤ Real.exp (c*A)*H+Real.exp (c*A)*H from le_of_eq (by ring))
  have hn : (256:ℕ) ≠ 0 := by decide
  let price := ‖v‖*s.reserve
  have hb : 0 ≤ price := mul_nonneg (norm_nonneg _) s.reserve_pos.le
  let f z := sensorCost q K * (price + ‖Y z‖)
  have hc' := sensorCost_nn q K
  refine ⟨f,?_,fun z => mul_nonneg hc' (add_nonneg hb (norm_nonneg _)),?_⟩
  · have hs : s.reserve ≤ Real.exp (8*A) := by
      refine ha.reserve.trans_eq ?_
      rw [←Real.exp_nat_mul]
      push_cast
      ring_nf
    have hu := ((Even.Bound.constant (Real.norm_of_nonneg hb).le).add hY.norm hn).scale
      (sensorCost q K)
    rw [Real.norm_of_nonneg hc'] at hu
    refine hu.mono ?_
    have h₁ := mul_le_mul hh.1 hs s.reserve_pos.le hc
    have hd := s.pos
    have h₂ : Real.exp (8*A)+2 ≤ Real.exp (9*A) := by
      rw [show 9*A=8*A+A by ring,Real.exp_add]
      have h₃ : 3 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
      nlinarith only [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 8*A),h₃]
    refine (mul_le_mul hm (add_le_add h₁ le_rfl) (by exact add_nonneg hb (add_nonneg hc hc))
      (Real.exp_pos _).le).trans ?_
    refine le_trans (b:=Real.exp A*(Real.exp (9*A)*(Real.exp (c*A)*H))) ?_ (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right h₂ hc)) (Real.exp_pos _).le
      ring
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  · filter_upwards [hy] with z hY
    intro x
    have hK : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
    have he := h.frozen_kinetic_sensor hl z (v:=v) (D:=b.earlierJet k X v a l z) hp
      ((mul_le_mul_of_nonneg_right hK s.reserve_pos.le).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left hb) x
    exact he.trans ((mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc' (s.grid.unit _ hl)) (add_nonneg hb (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hY.trans (le_abs_self _))) hc'))

theorem panel_fill (hh : b.PanelWide (i+1) X v a H c) (hl : l ∈ b.faces i)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((c+11)*A)))
    (hr : Guard ((ν₀).restrict (h.safe ((level) (i+1)))) (fun x => h.frozen_touch l x \ E)
      (fun z x => ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) x‖) ((A^32)⁻¹*H)) :
    Guard ((ν₀).restrict (h.safe ((level) (i+1)))) (h.frozen_touch l)
      (fun z x => ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) x‖) (2*((A^32)⁻¹*H)) := by
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := hr
  have ht := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound
  obtain ⟨Y,hY,_,hy⟩ := PanelWide.envelope b hh ht hp hm ha
  have hx := (hY.short E he).indicator hE
  let G := fun z => ‖hx.measured.mk _ z‖
  have hg : Measurable G := hx.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z y => F z y + G z,hF.add (hg.comp measurable_fst),
    fun z x => add_nonneg (h₁ z x) (hn z),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    exact ⟨b+G z,fun x => add_le_add (hb x) le_rfl⟩
  · intro x
    have hu : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
    have hg' := hx.major hg.aestronglyMeasurable (hx.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hx.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    refine ((h₃ x).add (hg'.mono_measure Measure.restrict_le_self) (by decide)).mono ?_
    rw [two_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm _ H,←Real.exp_add,show (c+10)*A + -((c+11)*A) = -A by ring]
    exact mul_le_mul_of_nonneg_right hb hu
  · filter_upwards [h₄,ae_restrict_of_ae hy,ae_restrict_of_ae hx.measured.ae_eq_mk]
      with z hz hz' hmk
    intro x h₅
    by_cases h : z ∈ E
    · refine (hz' x).trans ((le_abs_self _).trans ?_)
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (h₁ z x))
      unfold G
      rw [←hmk,indicator_of_mem h,Real.norm_eq_abs]
    exact (hz x ⟨h₅,h⟩).trans (le_add_of_nonneg_right (hn _))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

