import PaperAlignment.ShapeChordFee
import PaperAlignment.ShapeChordWavePrice
import PaperAlignment.ShapeChordWave

/-! The finite-cutoff majorant for the physical secants applies on
the entire probability space. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
variable (U : Shield.Reset.Reference (h.contact p.bound p.arc))

local notation "R₀" => (t₀)/(β/2)

def modeFee (v : Input) (l : ℝ) (k : Grid 4) (z : ℕ → Ω) :=
  (Reference.coefficient (t₀) U.G k)^2*((R₀)*(principalFee p h U v +
    ((1+amplification m)^(k₀)*inputFee h v l z)*(R₀)))

theorem modeFee_moment (v : Input) (l : ℝ) (k : Grid 4) {n : ℕ} (hn : n ≠ 0) :
    MemLp (modeFee p h U v l k) n ν₀ := by
  have ht := ((inputFee_moment h v l hn).const_mul ((1+amplification m)^(k₀))).const_mul (R₀)
  have he := (((memLp_const (principalFee p h U v)).add ht).const_mul (R₀)).const_mul
    ((Reference.coefficient (t₀) U.G k)^2)
  refine (memLp_congr_ae ?_).mp he
  refine .of_forall fun z => ?_
  dsimp only [modeFee,Pi.add_apply]
  rw [mul_comm (R₀) ((1+amplification m)^(k₀)*inputFee h v l z)]

theorem history_change {t l : ℝ} (g : (F.pinned r₁).Room (w + t • v))
    (hv : v.1 = 0) (hl : r₁.val = r₀.val + t*l) (ht : t ≠ 0)
    (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂ν₀, ‖t⁻¹ • ((F.pinned r₁).potentialAt j (w+t • v) z -
      (F.pinned r₀).potentialAt j w z)‖ ≤ (1+amplification m)^j * inputFee h v l z := by
  filter_upwards [input_change h g hv hl] with z hz
  have he : dist (w+t • v).2.1.2.2 w.2.1.2.2*(F.pinned r₁).reserve ≤ |t| * inputFee h v l z := by
    change dist (w.2.1.2.2 + t • v.2.1.2.2) w.2.1.2.2*_ ≤ _
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (inputFee_ge h v l z) (abs_nonneg _)
  have hh := history_scaled g h z hj he hz
  refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq ?_)
  rw [Real.norm_eq_abs,abs_inv,mul_left_comm |t|⁻¹,inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]

variable {l : ℝ} (ha : ∀ n, (F.pinned (rₐ n)).Room (w + θ n • v))
  (V : ∀ n, Shield.Reset.Reference ((ha n).contact (reroute p (rₐ n)).bound (reroute p (rₐ n)).arc))
  (hG : ∀ n, (V n).G = U.G) (h₂ : v.1 = 0)
  (hc : Chord θ (fun n => (rₐ n).val) (fun _ => r₀.val) r₀.val l)
  (ht : Tendsto θ atTop (𝓝 0))

include hG h₂ in
theorem mode_dominated (hl : ∀ n, (rₐ n).val = r₀.val + θ n*l) (k : Grid 4)
    (n : ℕ) (hn : θ n ≠ 0) :
    ∀ᵐ z ∂ν₀, |modeDiff p h U ha V k n z| ≤ modeFee p h U v l k z := by
  filter_upwards [history_change h (ha n) h₂ (hl n) hn p.bound] with z hz
  exact marked_price p h U (ha n) (V n) (hG n) hn k z hz

end ShapeGauges
end Critical.Shield.Method.Vary
end