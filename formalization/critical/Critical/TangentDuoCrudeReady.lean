import Critical.TangentDuoCrudePower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointCrudeReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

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

open Shot
open scoped ContinuousMap

open VaryMatrix Tangent
namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {x : State} {k n : ℕ} {t : ℝ} {a : s.Room (-A,x,0)}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

structure CrudeReady (m : Method q.setup) (B A : ℝ) (n : ℕ) : Prop where
  one : 1 ≤ A
  depth : crudeDepth m ≤ A
  init : crudeStart B ≤ A
  reserve : crudeReserve q B ≤ A
  absorb : (2*sandwichPrice β)*crudePower A n ≤ Real.exp ((2+β/8)*A)

theorem crude_ready (m : Method q.setup) (B : ℝ) (n : ℕ) :
    ∀ᶠ A in atTop, CrudeReady m B A n := by
  let c := β/8
  let d := 2*(n+1)+2
  have hp : 0 < c := div_pos q.beta (by norm_num)
  have he := (tendsto_id.const_mul_atTop hp).eventually
    ((Real.tendsto_exp_div_pow_atTop d).eventually
      (eventually_ge_atTop (2*sandwichPrice β/c^d)))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (crudeDepth m),
    eventually_ge_atTop (crudeStart B),eventually_ge_atTop (crudeReserve q B),he]
    with A ha hm hu hr hx
  refine ⟨ha,hm,hu,hr,?_⟩
  have h₀ := zero_lt_one.trans_le ha
  change 2*sandwichPrice β/c^d ≤ Real.exp (c*A)/(c*A)^d at hx
  have hh : 2*sandwichPrice β*A^d ≤ Real.exp (c*A) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow] at hx
    apply le_of_mul_le_mul_right _ (by positivity : 0 < c^d)
    convert hx using 1
    ring
  rw [crudePower,← mul_assoc,add_mul,Real.exp_add,mul_comm (Real.exp (2*A))]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem CrudeReady.sandwich (hd : CrudeReady m B A n)
    (hw : ∀ᶠ u in 𝓝 (-A,x,0), s.Room u) (hg : 1 ≤ x.2.1*A)
    (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k) (e : State)
    (p : UnitTorus × UnitTorus) :
    let b := a.contact hk ht
    ∀ᵐ z ∂(ν₀).restrict (a.safe k), (∀ c : ℝ, ∀ i < k, a.feasible z c n i = Set.univ) →
      ‖Reading.report b.positive (Shot.sandwich b z e (a.tangentJet k z (0,e,0))) p‖ ≤
        (Real.exp t)^2 * (Real.exp ((2+β/8)*A)*‖e‖) := by
  intro b
  refine ((a.tangentJet_eq hw hk (0,e,0)).and (ae_restrict_mem (a.safe_meas hk))).mono ?_
  rintro z ⟨hz,hs⟩
  intro hfull
  rw [hz]
  obtain ⟨h₁,h₂⟩ := a.crude_jet hk hg hd.one hd.depth hd.init hd.reserve hs hfull e
  have h₃ : b.S = (Real.exp t)^2 := by change (Real.exp (-(-t)))^2 = _; rw [neg_neg]
  have h₄ := mul_nonneg (sandwichPrice_nonneg q.beta) b.positive.le
  refine (a.sandwich_contact hk ht z e (a.jet (0,e,0) s.surface k z) p).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) h₄).trans ?_)
  calc
    _ = b.S * ((2*sandwichPrice β)*crudePower A n*‖e‖) := by ring
    _ ≤ _ := by
      rw [h₃]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.absorb
        (norm_nonneg _)) (sq_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
