import Critical.TangentColumnBudget
import Critical.TangentColumnKernel
import Critical.TangentColumnTelescope
import Critical.TangentColumnRoles

/-! All frequencies: ordinary mixed tests on every physical arc of a plate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnScreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



open Cubic.Warm


open Shot

def PlaneCosts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}, N ≤ A → A ≤ 2*N →
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) → w ∈ Plate β J A →
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ {j : ℕ} (hj : j < s.grid.k), hw.self_of_nhds.Activation j (Real.exp (-(1/50)*A)) →
    ∀ {y : ℝ}, (hy : y ∈ s.grid.arc j) → -A ≤ y → y ≤ -A/100 →
    ∀ (k : I) (x : UnitTorus), Capped ν₀ 2 (fun z =>
      ⟪waveTest y x,ordinaryColumn (hw.self_of_nhds.contact hj.le hy) z k⟫_ℂ)
      (Cubic.Warm.reach N*w.2.1.2.1/radiusTime y)

private theorem plane_time (φ : UnitTorusMollifier) :
    ∀ᶠ A : ℝ in atTop, Real.exp (-A)*φ.radius < 1/2 ∧
      2*Real.pi*Real.exp (-A/100) ≤ 1 := by
  have hh : Tendsto (fun u : ℝ => Real.exp (-u)*φ.radius) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id).atTop_div_const (by norm_num : (0:ℝ) < 100))
  have hπ : Tendsto (fun u : ℝ => 2*Real.pi*Real.exp (-u/100)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_div] using ht.const_mul (2*Real.pi)
  exact (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (hπ.eventually (ge_mem_nhds zero_lt_one))

theorem plane_costs (hB : 0 < B) (hm : MovingProbes m) (hC : 0 < C)
    (hc : ∀ᶠ N in atTop, PlateEntries W φ m B J R C N) :
    ∀ᶠ N in atTop, PlaneCosts W φ m B J R N := by
  obtain ⟨K,hK,hk⟩ := plane_price
  let D := switchPrice φ β J K C
  have hβ := q.beta
  have hD : 0 ≤ D := by unfold D switchPrice microFee; positivity
  have hd : 0 ≤ resetPrice β B D := by unfold resetPrice restartFee;positivity
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp ((column_layers W φ m B).and (plane_time φ))
  filter_upwards [hc,eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),reset_absorb hd]
    with N he hN hn hf
  intro A s w hl hu hw hp hth j hj ha y hy hyl hyu k x
  let h := hw.self_of_nhds
  let a := h.contact hj.le hy
  have hA := hn.trans hl
  obtain ⟨hg,hv,_,hM⟩ := unmarked_strength hp hA
  obtain ⟨hu₁,hu₂,hu₃⟩ := pulse_price_budget (φ:=φ) hK.le hC.le q.beta hp hA rfl
  have hid : a.S = radiusTime y := by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]
  have hb : a.S ≤ 1 := by
    rw [hid]
    exact pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith only [hA,hyu]))
  obtain ⟨i,t,hij,ht,h₁,h₂,h₃⟩ := cut_plane hj hy hyl (a.a.pos k)
  let b := h.contact (hij.trans hj.le) ht
  have hid' : b.S = radiusTime t := by
    change Real.exp (- -t)^2 = Real.exp t^2;rw [neg_neg]
  have hS : b.S ≤ a.S := by
    rw [hid,hid']
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h₁) _
  obtain ⟨hd₁,hd₂,hd₃⟩ := h₀ A (hN.trans hl)
  let Z := D*Arc.Scale.price (-w.1) 4
  have hz : Capped ν₀ 2 (fun z => wash t (planeColumnResidual b z k)) (b.S*Z) := by
    rcases h₃ with ⟨ht₀,hk'⟩|⟨rfl,h₀'⟩
    · have hscale := Arc.Scale.pos (hA.trans hp.1) 2
      have hh := he hl hw hp hth (hij.trans_lt hj) ht ht₀ (h₁.trans hyu) 2 (by decide)
      have hr : b.S*b.a.ω k ≤ 1 := by rw [hid'];exact hk'
      exact (hk b hid' (mul_nonneg hC.le hscale.le) hh k hr).mono
        (mul_le_mul_of_nonneg_left hu₂ b.positive.le)
    have hi : h.data.i.ε * φ.radius < 1/2 := by
      rw [data,record_scale]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hp.1)) φ.radius_nonneg) hd₂
    exact (h.start_column hp hA hi ht h₀' k).mono (mul_le_mul_of_nonneg_left hu₁ b.positive.le)
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h₁.trans hyu)) (by positivity)).trans hd₃
  have hδ := (hd₁ h hij hj.le ha ht hπ k).mono hu₃
  have hr := restart_price a b k rfl hB (by rw [hid,hid']; exact h₂)
  have hs := wash_restarted a b (a.principal.trans b.principal.symm) rfl hid hid' hS hr hz hδ
  refine h.point_column hm hj.le hy k ?_ x
  refine (wash_column a (B:=(1+restartFee B)*(Z+(4*Z+Z)/β)) hb
    (hs.mono (le_of_eq (by ring)))).mono ?_
  rw [hid]
  refine div_le_div_of_nonneg_right ?_ (Alarm.Mass.pos y).le
  have hu' := hf hl hu hp.1 hM hg hv
  refine le_trans (le_of_eq ?_) (hu'.trans (half_le_self (by
    unfold Cubic.Warm.reach;have := zero_lt_one.trans_le hn;positivity)))
  unfold Z resetPrice
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
