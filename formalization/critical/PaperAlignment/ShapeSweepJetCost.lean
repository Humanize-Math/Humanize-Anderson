import PaperAlignment.ShapeSweepJetFee

/-! The two samples employ the same screening grid. There is no comparison
of grids in this estimate, and no variation in the logarithmic cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetCost : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

variable {r₂ : Shape} {t : ℝ} (p : (F.pinned r₀).Large X Z)
    (b : (F.pinned r₀).Shot (-Critical.Budget.a*Z)) (hf : Controlled Z f)

include p hf in
theorem joint_lip
    (h : (F.pinned r₂).Room w) (g : (F.pinned r₁).Room u) (z : ℕ → Ω) {T : ℝ}
    (h₀ : 0 ≤ T) (h₁ : ∀ i k, |h.data.G i k - g.data.G i k| ≤ T)
    (h₂ : ‖(F.pinned r₂).potentialAt (F.grid.firstFace (-Critical.Budget.a*Z)) w z -
      (F.pinned r₁).potentialAt (F.grid.firstFace (-Critical.Budget.a*Z)) u z‖ ≤ T) :
    |(reroute b r₂).stillObserved (Lens.dampRate Z) f w z - (reroute b r₁).stillObserved (Lens.dampRate Z) f u z| ≤
      X^16 * T := by
  let px := reroute b r₂
  let py := reroute b r₁
  rw [h.potential,g.potential] at h₂
  have hx : 1 / (h.contact px.bound px.arc).S ≤ X := by
    change 1 / RealAxis.HeatSymbol.time (-(-Critical.Budget.a*Z)) ≤ X
    rw [RealAxis.HeatSymbol.time,p.account.ambient,one_div,← Real.exp_nat_mul,← Real.exp_neg,
      Real.exp_le_exp]
    push_cast
    have hh := p.charges.pos
    have ha := p.charges.low
    unfold Critical.Budget.a
    linarith
  have hd := Lens.Pin.seen_lip h.cube g.cube h₀ h₁ (h.contact px.bound px.arc)
    (g.contact py.bound py.arc) z rfl rfl rfl p.screen
    hx ((g.bounded py.bound _).trans p.spread)
    h₂ p.big (σ := Lens.dampRate Z) (Real.exp_pos _) p.damping h.near g.near q.short
  rw [px.still_eq _ _ h,py.still_eq _ _ g]
  refine (hf.lip _ _).trans ((realPart_lipschitz.dist_le_mul _ _).trans ?_)
  rw [NNReal.coe_one,one_mul]
  exact ((p.kernel _ _).trans (mul_le_mul_of_nonneg_left hd p.account.pos.le)).trans_eq
    (by ring)

theorem history_exp_bound (F : ShapeGauges W φ ψ m B A) (hj : j ≤ F.grid.k) :
    (1+amplification m)^j ≤ Real.exp (historyExponent m*A) := by
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans F.grid.count) hA

include p hf in
theorem joint_cost (g : (F.pinned r₁).Room w) (h : (F.pinned r₂).Room (w+t • v))
    (ht : t ≠ 0) (hv : v.1 = 0) (hu : ‖v‖ ≤ Real.exp (8*A)) (hl : |l| ≤ 1)
    (hc : r₂.val = r₁.val + t*l) :
    ∀ᵐ z ∂ν₀, |((reroute b r₂).stillObserved (Lens.dampRate Z) f (w+t • v) z -
      (reroute b r₁).stillObserved (Lens.dampRate Z) f w z)/t| ≤
      X^16 * Real.exp (historyExponent m*A) * jointCharge φ ψ W X g.data.i z := by
  filter_upwards [input_change g h hv hc] with z hz
  let E := Real.exp (historyExponent m*A)
  let Y := jointCharge φ ψ W X g.data.i z
  have hh := charge_covers p.account g hu hl z
  have hY : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ht' := abs_pos.mpr ht
  have he : Y ≤ E*Y := le_mul_of_one_le_left hY
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) F.pos.le))
  have hd : dist (w+t • v) w ≤ E*Y*|t| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hh.1.trans he) ht'.le
  have hm : dist (w+t • v).2.1.2.2 w.2.1.2.2*(F.pinned r₂).reserve ≤ |t| * inputFee g v l z := by
    change dist (w.2.1.2.2 + t • v.2.1.2.2) w.2.1.2.2*_ ≤ _
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (inputFee_ge g v l z) (abs_nonneg _)
  have hv' := (ShapeGauges.history_scaled h g z b.bound hm hz).trans (mul_le_mul
    (history_exp_bound F b.bound) (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg t))
    (mul_nonneg (abs_nonneg _) (inputFee_nonneg g _ _ _)) (Real.exp_pos _).le)
  rw [mul_comm |t|,← mul_assoc] at hv'
  rw [abs_div,div_le_iff₀ ht']
  exact (joint_lip p b hf h g z (dist_nonneg.trans hd)
    (fun i j => (joint_dist h g i j).trans hd) hv').trans_eq (by unfold E Y; ring)

end ShapeGauges
end Critical.Shield.Method.Vary
end
