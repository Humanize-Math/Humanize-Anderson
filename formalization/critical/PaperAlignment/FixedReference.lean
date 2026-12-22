import PaperAlignment.FixedCriterion
import PaperAlignment.FixedGuard
import PaperAlignment.FixedTests
import Critical.ClockDiagonalScale

/-! The reference test rate does not depend on the size of the kinetic cube. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



open Shot

def ReferenceTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A < -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
    ∀ a ∈ (r.tests N n).good w, ∀ x₀ ∈ Band w (β/1024),
      matrixCube (g.frozenMatrix N w x₀) (1/64) → 1/(8*N) ≤ g.frozenVar N w x₀ →
      g.FixedReadings N w (direction a) x₀ (2 * fieldCost 1280 N (1/24000))

def ReferenceSpeeds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ n w, (r.tests N n).good w ⊆ ReferenceAllowed W φ m B J R N n w

theorem reference_budget :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A →
      let ε := Real.exp (-(2*(1/24000)*N))+4*Real.exp (-A)
      4*ε ≤ fieldCost 1280 N (1/24000) ∧
        (36*(4*ε)*(16*N)+2*(3*ε)*(16*N)^2)/d₀ ≤ fieldCost 1280 N (1/24000) := by
  have hrate : (0:ℝ) < 1/24000 := by norm_num
  have hr : (1:ℝ)/24000 ≤ 1/2 := by norm_num
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Reset.eventually_poly hrate 2 (19200/d₀)] with N hN hn
  intro A ha ε
  let E := Real.exp (-(2*(1/24000)*N))
  let D := Real.exp (-(1/24000)*N)
  have he : 0 < E := Real.exp_pos _
  have hd : 0 < D := Real.exp_pos _
  have hc : ε ≤ 5*E := by
    have hh : Real.exp (-A) ≤ E := Real.exp_le_exp.mpr (by
      linarith only [ha,mul_le_mul_of_nonneg_right hr (zero_le_one.trans hN)])
    unfold ε
    change E+4*Real.exp (-A) ≤ _
    linarith only [hh]
  have h₀ : E ≤ D :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonneg hrate.le (zero_le_one.trans hN)])
  have h₁ : D ≤ fieldCost 1280 N (1/24000) := le_mul_of_one_le_left hd.le (by norm_num)
  constructor
  · exact (show 4*ε ≤ 20*D by linarith only [hc,h₀]).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ) ≤ 1280) hd.le)
  refine le_trans ?_ h₁
  rw [div_le_iff₀ d₀_range.1]
  have h₂ : (19200/d₀)*N^2*E ≤ D := by
    refine (mul_le_mul_of_nonneg_right hn he.le).trans_eq ?_
    unfold E D
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ : N ≤ N^2 := by nlinarith only [hN]
  have h₄ : 19200*N^2*E ≤ D*d₀ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ d₀_range.1] at h₂
    exact h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right hc (zero_le_one.trans hN),
    mul_le_mul_of_nonneg_right hc (sq_nonneg N),mul_le_mul_of_nonneg_right h₃ he.le]

theorem physical_reference (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ R : ℝ, ∀ᶠ N in atTop,
      Gain W φ m B J R (rates.height φ β J) N r →
      BoundaryValues W φ m B J R N (Real.exp (-(4*r.c*N))) →
      Core W φ m B J R N → ReferenceSpeeds W φ m B J R N r →
      ReferenceTests W φ m B J R N r := by
  obtain ⟨X,hX⟩ := diagonal_sites h hb hβ d
  refine ⟨X,?_⟩
  intro r hk R
  filter_upwards [hX (r:=r) hk R,large_tests W φ m B hβ,reference_budget,
    safe_diagonal W φ m (J:=J) (R:=R) hβ hc,eventually_gt_atTop (0:ℝ)] with N h₁ h₂ h₃ h₄ hN
  intro hg hn ht hp n L A g w he ha hl hu hm a hv x₀ hx hg' hl'
  have hs := h₁ hg hn g he ha hl.le hm
  have hq := hs.room.self_of_nhds
  have ht' := hs.shot
  have hA := hl.le.trans (hm.top.trans hm.short)
  have hL := h₂ A ⟨ha,by linarith only [hA,hN]⟩ g
  have hE := h₄ ht g he ha hl.le hu hm ht' hq
  obtain ⟨hv',hs'⟩ := hp n w hv (ha.trans_lt (hl.trans hu)) g he ha hl hu hm hs.room ht' hq hL hE
  exact ht'.fixed_screen_rays hq hL (band_allows q.beta hx) (band_slice q.beta hx)
    ha hl hs.room hv' (Real.exp_pos _).le hE (hs' x₀ hx _) hN hg' hl' (h₃ ha)

end Gauge
end Critical.Shield.Method.Vary
