import Critical.SpatialRestartOrbitIce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitFrostPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


theorem frost_error_small (a : FrostLensCharges q) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {N g H S t R ρ F : ℝ}, 1 ≤ N → N ≤ A → 1 ≤ g*A → 0 ≤ H →
      0 < S → S ≤ t → t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      liveError A c H (a.D+a.L) a.γ a.T a.ε S t ≤
        insertionRate N*g^2*H/t^3/128*Cubic.Warm.loss N ρ F t R := by
  filter_upwards [eventually_ge_atTop (10:ℝ),shifted_cross_small a.hγ c (a.D+a.L),
    shifted_cross_small a.hε c a.T]
    with A ha h₁ h₂ N g H S t R ρ F hn hl hg hh hs hu ht hv
  have hp := hn.trans hl
  have he : a.T/t ≤ a.T*A/S^2 :=
    div_le_div₀ (by have := a.hT; positivity) (le_mul_of_one_le_right a.hT.le hp)
      (sq_pos_of_pos hs) ((show S^2 ≤ S by rw [sq]; exact mul_le_of_le_one_right hs.le (hu.trans ht)).trans hu)
  have hc : (a.T/t)^2*Real.exp (-(a.ε*A^2))*(4*Real.exp (c*A)*H) ≤
      crossFee A c a.T a.ε S * H := by
    have ha' := one_le_pow₀ (Real.one_le_exp_iff.mpr (zero_le_one.trans hp)) (n:=9)
    have hq : (a.T/t)^2*4 ≤ 72*Real.exp A^9*(a.T*A/S^2)^2*3 := by
      have hl' : 4 ≤ 72*Real.exp A^9*3 := by linarith only [ha']
      rw [mul_right_comm _ _ (3:ℝ),mul_comm]
      have := a.hT
      have := hs.trans_le hu
      exact mul_le_mul hl' (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)
    unfold crossFee
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hq
      (show 0 ≤ Real.exp (-(a.ε*A^2))*Real.exp (c*A)*H by positivity)).trans_eq (by ring))
  have hs' := hs.trans_le hu
  have ht' := (exclusion_rates (c:=ρ) (d:=F) hn hl hg hs' ht hh).2 R
  have hk : 64*Real.exp (-330*A) ≤ Real.exp (-320*A) := by
    rw [show -320*A = 10*A + -330*A by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (10*A),ha]) (Real.exp_pos _).le
  unfold liveError
  linarith only [hc,ht',mul_le_mul_of_nonneg_right hk hh,
    mul_le_mul_of_nonneg_right (h₁ hs hv) hh,mul_le_mul_of_nonneg_right (h₂ hs hv) hh]


def frostReadCost (a : FrostLensCharges q) (S t Y : ℝ) :=
  S⁻¹*((a.L/S^2*(a.L/S^2))*(radialCost a.hκ*Real.exp t^4*Y))

theorem frost_price {ξ : ℝ} (hξ : 0 < ξ) (a : FrostLensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t : ℝ}, N ≤ A → 0 ≤ H → 0 < S →
      S ≤ Real.exp t^2 → Real.exp t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      Real.exp t^2/S = Real.exp 4^2 →
      liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
        frostReadCost a S t (Real.sqrt (N^ξ)*H) ≤
          N^ξ*H/(radiusTime t)^3/8 := by
  let L := a.L^2*radialCost a.hκ*(Real.exp 4^2)^5
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (frost_error_small a c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp (tendsto_rpow_atTop hξ)).eventually
      (eventually_ge_atTop (16*L))]
    with N hn hn' hr he A H S t hA hH hS ht hu hSt hEq
  have ha := hn'.trans hA
  have hp := Real.exp_pos t
  have hc := h₀' A (hn.trans hA) (N:=1) (g:=1) (R:=0) (ρ:=0) (F:=0) le_rfl
    ha (by rw [one_mul]; exact ha) hH hS ht (pow_le_one₀ hp.le hu) hSt
  have hm : Cubic.Warm.loss 1 0 0 (Real.exp t^2) 0 ≤ 2 := by
    simp only [Cubic.Warm.loss,Real.rpow_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
    linarith only [Real.exp_le_one_iff.mpr (show -(300*(1:ℝ)) ≤ 0 by norm_num)]
  have hL : 16*L ≤ Real.sqrt (N^ξ) := by rw [Real.sqrt_eq_rpow]; exact he
  have hg : L * Real.sqrt (N^ξ) ≤ N^ξ/16 := by
    have hg' := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (N^ξ))
    rw [mul_assoc, ←sq,Real.sq_sqrt (zero_le_one.trans hr)] at hg'
    linarith only [hg']
  have hb : frostReadCost a S t (Real.sqrt (N^ξ)*H) =
      L * Real.sqrt (N^ξ)*H/(Real.exp t^2)^3 := by
    unfold frostReadCost L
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
  let B := N^ξ*H/(Real.exp t^2)^3
  have hB : 0 ≤ B := (show 0 ≤ H/(Real.exp t^2)^3 by positivity).trans hj
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 2))) hi).trans ?_
  rw [show N^ξ/16*H/(Real.exp t^2)^3 = B/16 by unfold B; ring]
  change B/128*2+B/16 ≤ B/8
  linarith only [hB]

theorem frost_margin {ξ : ℝ} (hξ : 0 < ξ) (hA : 2048 ≤ β*A) (hN : 1 ≤ N) (hH : 0 ≤ H) (t : ℝ) :
    Real.exp (β*A/128)*H/(radiusTime t)^3 * Real.exp (-(β*A/32)) ≤
      N^ξ*H/(radiusTime t)^3/8 := by
  have hx : Real.exp (β*A/128)*Real.exp (-(β*A/32)) ≤ 1/8 := by
    rw [← Real.exp_add,show β*A/128 + -(β*A/32) = -(3*β*A/128) by ring,Real.exp_neg,
      one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 8)]
    linarith only [hA,Real.add_one_le_exp (3*β*A/128)]
  have hn : 1 ≤ N^ξ := Real.one_le_rpow hN hξ.le
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hx.trans (div_le_div_of_nonneg_right hn
      (by norm_num : (0:ℝ) ≤ 8))) hH) (pow_nonneg (Alarm.Mass.pos t).le 3)
  convert hu using 1 <;> ring

local notation "back" => (t-4)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem frost_time (hA : 100 ≤ A) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (ht' : -A/100 ≤ t) : s.Shot (back) := by
  have hs : s.grid.logPoint 0 ≤ (back) := by
    refine (s.grid.logPoint_mono (Nat.zero_le _)).trans
      ((s.flat_shot b.grid 0).arc.1.trans ?_)
    rw [b.grid.first]
    exact b.grid.fit.first_interval.2.trans (by
      linarith only [hA,ht',Real.log_le_sub_one_of_pos s.pos])
  have hf := s.grid.first_spec hs ((sub_le_self t (by norm_num : (0:ℝ) ≤ 4)).trans
    (ht.2.trans (s.grid.logPoint_mono hl)))
  exact ⟨hf.1,hf.2⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_scale (h : s.Room w) (r : s.Shot (back))
    (hA : Real.exp 4^2 ≤ A) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) :
    let S := (h.contact r.bound r.arc).S
    128*S ≤ Real.exp t^2 ∧ Real.exp t^2/S = Real.exp 4^2 ∧
    s.grid.firstFace (back) ≤ l ∧ s.grid.t l ≤ A^(2*1)*s.grid.t (s.grid.firstFace (back)) := by
  intro S
  have hs : S = Real.exp (back)^2 := by
    change RealAxis.HeatSymbol.time (-(back)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hS : 0 < S := (h.contact r.bound r.arc).positive
  have hu : Real.exp t^2 = Real.exp 4^2*S := by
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
    s.grid.first_le ((sub_le_self t (by norm_num : (0:ℝ) ≤ 4)).trans ht.2),?_⟩
  · have hx : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have hh : 16 ≤ Real.exp 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 4
      rw [←Real.exp_nat_mul] at hh
      norm_num at hh
      exact hh
    nlinarith only [hh]
  rw [hu] at ht₀
  rw [show 2*1 = (2:ℕ) by decide,sq,mul_assoc]
  refine ht₀.trans (mul_le_mul hA (hp.trans (mul_le_mul_of_nonneg_right hm
    (s.grid.pos _).le)) hS.le s.pos.le)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

