import Critical.TangentDuoPanelSingle
import Critical.TangentDuoPlateSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateTightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
/-- Lower the rough operator exponent to fit the predetermined comparison
window, keeping the same set of sensors and the same cutoff. -/
theorem terminal_tight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (v : Input) {H : ℝ}, ‖v‖ ≤ Real.exp (7*A)*H →
        ∀ l ≤ s.grid.k, Even.Capped (ν₀) 256 (fun z => h.tangentJet l z v)
          (Real.exp ((Board.frozenExponent q m.H K-16)*A)*H) := by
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


theorem panel_tight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {H : ℝ}, 0 ≤ H → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ k, b.PanelWide k X v (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
        H (Board.frozenExponent q m.H K-16) ∧
        ∀ l ≤ s.grid.k, ∀ z, ‖h.jointRate (coord (s.grid.firstFace (-β*A)+1)) l z‖ ≤
          Real.exp ((Board.frozenExponent q m.H K-16)*A) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,
    Board.terminal_tight W φ m B hp,annularGain_large 128,
    eventually_ge_atTop (4*φ.radius)]
    with A hc hjet hg hφ
  intro s x h θ D₀ b H hH h₁ X v hv ha k
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hprice : historyExponent m+16 ≤ Board.frozenExponent q m.H K-16 := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (Room.allGain_nn m K) q.setup.loss.pos.le]
  refine ⟨?_,?_⟩
  swap
  · intro l hl z
    have hu : ‖h.jointRate (coord (s.grid.firstFace (-β*A)+1)) l z‖ ≤
        Real.exp ((historyExponent m+16)*A) :=
      (h.jointRate_bound (coord (s.grid.firstFace (-β*A)+1)) hl z).trans ((hc h heps _ _ hl).trans
        (mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])))
    exact hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hprice s.pos.le))
  let L := Real.exp ((Board.frozenExponent q m.H K-16)*A)*H
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hc' : historyExponent m + 39 ≤ (Board.frozenExponent q m.H K-16) := by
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
      (2*Real.exp ((Board.frozenExponent q m.H K-16)*A)*H) := by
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


end FlatBoard

namespace Board
open Room

theorem SensorSetup.plate_window {u : ℝ} (g : SensorSetup W φ m B K u)
    (family : Alarm.Family m) :
    FrozenPrepared W φ m B ((frozenExponent q m.H K-16)+42) := by
  let c := frozenExponent q m.H K
  have hc : 0 ≤ c := frozenExponent_nonneg m K
  obtain ⟨C,_,hp'⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K
    (add_nonneg (le_max_left 0 c) (by norm_num : (0:ℝ) ≤ 26))).choose_spec
    rfl ((le_max_left _ _).trans g.width) g.localized family
  rw [show (frozenExponent q m.H K-16)+42 = max 0 c + 26 by
    rw [max_eq_right hc]; unfold c; ring]
  exact ⟨1,K,C,zero_le_one,hp'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
