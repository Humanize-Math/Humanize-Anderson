import Critical.TransitHeatQuiet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room

/-- The drift of the screening matrix is charged only on the support of
the masks. Polynomial packing losses use a strict part of the exponent. -/
theorem rare_window (q : Plan β) (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A in atTop, ∀ {j : ℕ}, (j:ℝ) ≤ q.setup.loss.K*A →
      2*((j:ℝ)*((2*(A^(d+2)+2)+1)^4*Real.exp (-c*A))) ≤ Real.exp (-(3*c/4)*A) := by
  filter_upwards [polynomial_margin (2*q.setup.loss.K*7^4) (1+(d+2)*4)
    (show 3*c/4 < c by linarith), eventually_ge_atTop (1:ℝ)] with A hp ha j hj
  have ha₀ := zero_lt_one.trans_le ha
  have hl := q.setup.loss.pos
  have ht := one_le_pow₀ (n:=d+2) ha
  have hb : (2*(A^(d+2)+2)+1)^4 ≤ (7*A^(d+2))^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hj
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (by positivity)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ hp)
  rw [pow_add A 1,pow_one,pow_mul]
  exact le_of_eq (by ring)

def driftCost (v : Input) (c A : ℝ) :=
  ‖kinetic v.2.1‖ * Real.exp (-(c/4)*A)

theorem weighted_price (m : Method q.setup) (n d p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ (v : Input) {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 → P ≤ Real.exp (-(3*c/4)*A) →
      (n:ℝ)*(A^p*gridPrice m v A D (Real.exp (2*A)) (heatReserve m) P j d) ≤
        tilePrice 0 A D + driftCost v c A := by
  filter_upwards [tile_price (W:=W) (φ:=φ) (B:=B) m n d p,polynomial_margin
    (8*(n:ℝ)) p (show c/4 < 3*c/8 by linarith)] with A ht hp s j hj v D P hd hP hu hr
  have hx : Real.sqrt P ≤ Real.exp (-(3*c/8)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hr.trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have ha := s.pos
  have hq := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8*(n:ℝ)*A^p)).trans hp)
    (norm_nonneg (kinetic v.2.1))
  have hg := ht hj 0 hd hP hu
  unfold gridPrice wholePrice at hg ⊢
  change _ ≤ tilePrice 0 A D + ‖kinetic v.2.1‖ * Real.exp (-(c/4)*A)
  dsimp only at hg ⊢
  simp only [Prod.snd_zero,Prod.fst_zero,map_zero,norm_zero,zero_mul,zero_add] at hg
  linarith only [hg,hq]

theorem inactive_price (m : Method q.setup) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      8*(A^(d+1+2))^7*gridPrice m 0 A D (Real.exp (2*A)) (heatReserve m) P j d ≤
        tilePrice 0 A D := by
  filter_upwards [tile_price (W:=W) (φ:=φ) (B:=B) m 8 d ((d+1+2)*7)] with A ht s j hj D P hd hp hu
  simpa only [Nat.cast_ofNat,pow_mul,mul_assoc] using ht hj 0 hd hp hu

end Room

end Gauge
end Critical.Shield.Method.Vary
