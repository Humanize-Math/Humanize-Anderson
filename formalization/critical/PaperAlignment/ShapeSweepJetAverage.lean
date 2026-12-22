import PaperAlignment.ShapeSweepJetCost
import PaperAlignment.ShapeSweepJetIntegral

/-! A signed difference of averages at a moving base point. All shape
gauges use the same grid. The numerical estimates use only one arbitrarily
chosen gauge, which may be pinned at shape zero. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetAverage : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {a : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

variable (p : (F.pinned r₁).Large X Z)
    (b : (F.pinned r₀).Shot (-Critical.Budget.a*Z)) (h : (F.pinned r₀).Room w) (hf : Controlled Z f)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*Z)
local notation "τ₀" => Lens.dampRate Z
local notation "E₀" => h.safe (j₀)

theorem secant_budget (p : (F.pinned r₁).Account X) (h : (F.pinned r₀).Room w)
    (hl : A/2 ≤ -w.1) (hq : ChargeBudget φ ψ W A) :
    Even.Bound ν₀ 2 (fun z => X^16 * Real.exp (historyExponent m*A) *
      jointCharge φ ψ W X h.data.i z)
      (X^16 * Real.exp (historyExponent m*A) * X^9) ∧
    (X^16 * Real.exp (historyExponent m*A) * X^9)^2 ≤ Real.exp (crudePrice m*A) := by
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hc := hq h.data.i (hl.trans_eq he.symm) (he.trans_le h.hi)
  rw [p.ambient]
  constructor
  · have hh := hc.scale (Real.exp (2*A)^16 * Real.exp (historyExponent m*A))
    rw [Real.norm_of_nonneg (by positivity)] at hh
    exact hh
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    ← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  have hb : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right hb F.pos.le,F.pos]

include hf p in
theorem moving_average {e : ℝ} (hl : A/2 ≤ -w.1)
    (hq : ChargeBudget φ ψ W A)
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hv : v.1 = 0) (hu : ‖v‖ ≤ Real.exp (8*A)) (hvel : |l| ≤ 1)
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (a n))
    (hw : ∀ n, (a n).1 = w.1) (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n*l)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (hd : Chord θ (fun n => a n+θ n • v) a w v)
    (hs : let d := b.stillJet τ₀ f h v (potentialTrend h (-Critical.Budget.a*Z) v l); IntegrableOn d (E₀) ν₀ → |∫ z in (E₀), d z ∂ν₀| + Real.exp (-A) < e) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still Z f (a n) -
      (F.pinned (rₐ n)).still Z f (a n+θ n • v)| ≤ e*θ n := by
  let R (n : ℕ) (z : ℕ → Ω) :=
    ((reroute b (rₐ n)).stillObserved τ₀ f (a n+θ n • v) z -
     (reroute b (rᵦ n)).stillObserved τ₀ f (a n) z)/θ n
  have hi (n) : Integrable (R n) ν₀ := by
    exact (((reroute b (rₐ n)).integrable_still _ hf _).sub
      ((reroute b (rᵦ n)).integrable_still _ hf _)).div_const _
  obtain ⟨hg,hR⟩ := secant_budget p.account h hl hq
  have hc' (n) : ∀ᵐ z ∂ν₀, ‖R n z‖ ≤ X^16 * Real.exp (historyExponent m*A) *
      jointCharge φ ψ W X h.data.i z := by
    have hi' : (hb n).data.i.ε = h.data.i.ε := by
      simp only [Room.data,record_scale,hw n]
    filter_upwards [joint_cost p (reroute b r₁) hf (hb n) (ha n) (ht n).ne'
      hv hu hvel (hr n)] with z hz
    rw [Real.norm_eq_abs]
    unfold jointCharge at hz
    rw [hi'] at hz
    exact hz
  have hlim := regular_still b h (σ := Lens.dampRate Z) (Real.exp_pos _) hf ha hb hw hv hc hd
  filter_upwards [Critical.Shape.Sweep.averages_signed (h.safe_meas b.bound)
    hbad hg hR hi hc' hlim hs] with n hn
  unfold R at hn
  rw [integral_div,integral_sub ((reroute b (rₐ n)).integrable_still _ hf _)
    ((reroute b (rᵦ n)).integrable_still _ hf _),abs_div,abs_of_pos (ht n),
    div_le_iff₀ (ht n)] at hn
  rw [abs_sub_comm,(reroute b (rₐ n)).average_still hf (ha n),
    (reroute b (rᵦ n)).average_still hf (hb n)]
  exact hn

end ShapeGauges
end Critical.Shield.Method.Vary
end
