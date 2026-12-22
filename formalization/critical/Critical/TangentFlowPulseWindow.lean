import Critical.TangentFlowPulseTape
import Critical.TangentFlowSpaceAccept
import Critical.AnnulusEvenSums

/-! The covariance window for a heat slot after cutting the input noise. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Tangent.Even Cubic.Warm

private theorem slot_cap {F : (ℕ → Ω) → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ᵐ z ∂ν₀, ‖F z‖ ≤ b) : Capped ν₀ 4 F b :=
  (Bound.constant (x := b) (μ:=ν₀) (p:=4) (Real.norm_of_nonneg hb).le).capped.major
    (hf.mono fun _ hh => hh.trans (Real.norm_of_nonneg hb).ge)

/-- The properties of a covariance window independent of its short-distance
    size. They are stable under differencing two readings at a jump. -/
structure SlotLocal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (N θ c d s A : ℝ) : Prop where
  long : ∀ R ≥ zone N d θ s, 2*R ≤ dist p.1 p.2 →
    Capped ν₀ 4 X (A * Cubic.Warm.loss N c d s R)
  keep : ∀ R ≥ zone N d θ s, ∃ Y : (ℕ → Ω) → ℂ,
    Measurable[(rawInfo W (Metric.closedBall p.1 R)).space] Y ∧
    (∀ n : ℕ, MemLp Y n ν₀) ∧ Capped ν₀ 4 (X-Y) (A * Cubic.Warm.loss N c d s R)

theorem SlotLocal.window {X : (ℕ → Ω) → ℂ} {p : Ends} {c σ G : ℝ}
    (hu : SlotLocal W X p N θ c d σ G) (hb : Bound ν₀ 4 X (G/2)) :
    Cubic.Warm.Window W X p N θ c d σ G :=
  ⟨hb,hu.long,hu.keep⟩

theorem SlotLocal.jump {X Y : (ℕ → Ω) → ℂ} {p : Ends} {c σ G : ℝ}
    (hx : SlotLocal W X p N θ c d σ (G/2)) (hy : SlotLocal W Y p N θ c d σ (G/2)) :
    SlotLocal W (X-Y) p N θ c d σ G := by
  constructor
  · intro R hr hxy
    exact ((hx.long R hr hxy).sub (hy.long R hr hxy) (by decide)).mono (by linarith)
  · intro R hr
    obtain ⟨u,hu,hu',gu⟩ := hx.keep R hr
    obtain ⟨v,hv,hv',gv⟩ := hy.keep R hr
    refine ⟨u-v,hu.sub hv,fun n => (hu' n).sub (hv' n),?_⟩
    rw [sub_sub_sub_comm]
    exact (gu.sub gv (by decide)).mono (by linarith)

theorem PulseCone.locality (h : s.Room w)
    {t D C c f G : ℝ} {ht : 0 < t} {hj : j < s.grid.k} {hy : y ∈ s.grid.arc j}
    {σ : ℝ} (hcone : PulseCone (h.readTape hj.le hy) ht (Real.sqrt σ) D C c)
    (hs : 0 < σ) (hD : 1 ≤ D) (hc : 0 < c) (hC : 0 < C) (hf : 4*f ≤ c)
    (hd : 4*D ≤ d) (hp : m.padding φ h.data.i s.grid j ≤ D*Real.sqrt σ)
    (hn : 1 ≤ N) (hθ : 0 ≤ θ) (hg : 0 ≤ G) (hcost : C ≤ σ^3*(G*N^d))
    (p : Ends) (X : (ℕ → Ω) → ℂ)
    (he : ∀ z, X z = physicalHeatSmoothedKernel ht
      ((h.readTape hj.le hy).field (m.restoredTape W φ h.data.i s.grid j z)) p) :
    SlotLocal W X p N θ f d σ G := by
  let r := Real.sqrt σ
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr' : r^6 = σ^3 := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hs.le]
  have hD' := zero_lt_one.trans_le hD
  have hd' : 0 ≤ d := by linarith only [hD,hd]
  have hcut {R : ℝ} (hu : zone N d θ σ ≤ R) : D*r ≤ R/4 := by
    have hu' := Real.one_le_rpow hn (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2))
    have h₀ : 1 ≤ N^(θ/2)+Real.log N := hu'.trans (le_add_of_nonneg_right (Real.log_nonneg hn))
    have hh := mul_le_mul hd h₀ zero_le_one hd'
    have h₁ := mul_le_mul_of_nonneg_right hh hr.le
    change d*(N^(θ/2)+Real.log N)*r ≤ R at hu
    linarith only [h₁,hu]
  have hk {R v A : ℝ} (hR : 0 ≤ R) (hv : R/4 ≤ v)
      (hz : r^6*A ≤ C*Real.exp (-(c*(v/r)))) :
      A ≤ G*Cubic.Warm.loss N f d σ R := by
    have hu' : f*(R/r) ≤ c*(v/r) := by
      rw [show f*(R/r) = 4*f*(R/4/r) by ring]
      exact mul_le_mul hf (div_le_div_of_nonneg_right hv hr.le) (by positivity) hc.le
    rw [hr'] at hz
    refine (le_of_mul_le_mul_left (hz.trans ?_) (by positivity : 0 < σ^3))
    refine (mul_le_mul hcost (Real.exp_le_exp.mpr (neg_le_neg hu')) (Real.exp_pos _).le
      (hC.le.trans hcost)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) hg) (by positivity)
  have hc' (R : ℝ) : 0 ≤ G*Cubic.Warm.loss N f d σ R := by unfold Cubic.Warm.loss; positivity
  constructor
  · intro R hu hdist
    have hu' := hcut hu
    have hR : 0 < R := by linarith only [mul_pos hD' hr,hu']
    refine slot_cap (hc' R) (.of_forall fun z => ?_)
    rw [he z]
    exact hk hR.le (v := dist p.1 p.2) (by linarith only [hdist,hR]) (hcone.size _ _ _)
  · intro R hu
    have hu' := hcut hu
    have hR : 0 < R/4 := (mul_pos hD' hr).trans_le hu'
    have hu'' : m.padding φ h.data.i s.grid j ≤ R/4 := hp.trans hu'
    obtain ⟨Y,hY,hy'⟩ := h.raw_completed hj p.1 hR
      (show 2*(R/4)+m.padding φ h.data.i s.grid j ≤ R by linarith only [hR,hu''])
    let a := h.readTape hj.le hy
    let V := fun z => physicalHeatSmoothedKernel ht (a.field (Y z)) p
    have hm : Measurable[(rawInfo W (testing R p.1)).space] V :=
      (continuous_const.inner continuous_id).measurable.comp ((a.field_meas (physicalHeatVector ht p.2)).comp hY)
    have hm' : Measurable V := hm.mono (rawInfo W (testing R p.1)).le le_rfl
    refine ⟨V,hm,fun n => ?_,slot_cap (hc' R) ?_⟩
    · refine MemLp.of_bound hm'.aestronglyMeasurable (C/r^6) (.of_forall fun z => ?_)
      rw [le_div_iff₀' (by positivity)]
      exact (hcone.size _ _ _).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hc.le (div_nonneg dist_nonneg hr.le)))))
    · filter_upwards [hy'] with z hz
      rw [Pi.sub_apply,he z]
      exact hk (by linarith only [hR] : 0 ≤ R) le_rfl (hcone.localize hu' hz p.2)

end Room
end Gauge
end Critical.Shield.Method.Vary

