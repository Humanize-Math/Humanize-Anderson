import Critical.TransitHeatFarBill
import Critical.TransitHeatQuietPanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)
namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j+1 < s.grid.k) (hy : y ∈ s.grid.arc (j+1))
    (hi : i < j) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans (Nat.lt_of_succ_lt hj))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


/-- The factor on the support of a changing mask is polynomial in the
window size. The full early-block charge is independent of that factor. -/
def nearLoss (n p : ℕ) (A : ℝ) := 8*(n:ℝ)*A^p

theorem near_price (m : Method q.setup) (n d p : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ (v : Input) {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      (n:ℝ)*(A^p*gridPrice m v A D (Real.exp (2*A)) (heatReserve m) P j d) ≤
        tilePrice 0 A D + nearLoss n p A*‖kinetic v.2.1‖*Real.sqrt P := by
  filter_upwards [tile_price (W:=W) (φ:=φ) (B:=B) m n d p] with A ht s j hj v D P hd hP hu
  have hg := ht hj 0 hd hP hu
  unfold gridPrice wholePrice at hg ⊢
  unfold nearLoss
  dsimp only at hg ⊢
  simp only [Prod.snd_zero,Prod.fst_zero,map_zero,norm_zero,zero_mul,zero_add] at hg
  linarith only [hg]

theorem far_price (m : Method q.setup) (n d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      (n:ℝ)*(8*(A^(d+1+2))^7*gridPrice m 0 A D (Real.exp (2*A)) (heatReserve m) P j d) ≤
        tilePrice 0 A D := by
  filter_upwards [tile_price (W:=W) (φ:=φ) (B:=B) m (n*8) d ((d+1+2)*7)] with A ht s j hj D P hd hp hu
  simpa only [Nat.cast_mul,Nat.cast_ofNat,pow_mul,mul_assoc] using ht hj 0 hd hp hu

/-- A second moment bound with an exceptional part confined to nearby
centres. Its price carries the square root of the actual exceptional mass. -/
def District {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (F : Y → ℝ)
    (close : Prop) (D C ρ : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ μ.real E ≤ ρ ∧ (∀ _ ∈ E, close) ∧
    (∃ G, Cost (μ.restrict Eᶜ) G D ∧ ∀ᵐ z ∂μ.restrict Eᶜ, F z ≤ G z) ∧
    ∃ G, Cost (μ.restrict E) G (D+C*Real.sqrt (μ.real E)) ∧ ∀ᵐ z ∂μ.restrict E, F z ≤ G z

theorem District.far {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {F : Y → ℝ}
    {close : Prop} {D C ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ∃ G, Cost μ G D ∧ ∀ᵐ z ∂μ, F z ≤ G z) :
    District μ F close D C ρ := by
  refine ⟨∅,MeasurableSet.empty,by simpa using hρ,by simp,by simpa using ht,fun _ => 0,?_⟩
  simp [Cost,sq_nonneg]


end Room

end Gauge
end Critical.Shield.Method.Vary
