import Critical.TransitGateBudget

/-! A common charge at the observation scale covers the two neighboring
stopping scales. The length bound applies to the sum of the two arc counts. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateReserveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



structure GateReserve (β ρ N V : ℝ) (r : Rules) : Prop where
  budget : GateBudget β N V r
  speed : ∀ M, N ≤ 2*M → cost r M ≤ V
  sum : ∀ n : ℕ, (n:ℝ) ≤ 2*(r.K*(2*N)^5) → (n:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32

theorem gate_reserve (r : Rules) (hp : 0 < β) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ρ < r.c/2) (hb : ρ < β/120) :
    ∀ᶠ N in atTop, ∃ V, GateReserve β ρ N V r := by
  let d : Rules := { r with
    K := 64*r.K
    c := r.c/2
    size := by linarith only [r.size]
    rate := half_pos r.rate }
  filter_upwards [gate_budget_decay d hp hρ hr hb,eventually_gt_atTop (0:ℝ)]
    with N ⟨V,h,h'⟩ hN
  have hk : 0 < r.K := by linarith only [r.size]
  have hs (M : ℝ) (hM : N ≤ 2*M) : cost r M ≤ V := by
    refine le_trans ?_ h.1
    change r.K*Real.exp (-r.c*M) ≤ (64*r.K)*Real.exp (-(r.c/2)*N)
    refine mul_le_mul (by linarith only [hk]) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hM r.rate.le]
  refine ⟨V,⟨hs N (by linarith only [hN]),h.2.1,?_⟩,hs,?_⟩
  · intro l hl
    exact h.2.2 _ (hl.trans (mul_le_mul_of_nonneg_right
      (show r.K ≤ d.K by change r.K ≤ 64*r.K; linarith only [hk]) (by positivity)))
  intro l hl
  exact h' _ (hl.trans_eq (by change 2*(r.K*(2*N)^5) = 64*r.K*N^5; ring))

theorem gate_count (hf : r.Follows p) (h₀ : 0 < N) (hN : N ≤ 2*M) (x : State) :
    (p.n:ℝ) ≤ r.K*(2*M)^5 := by
  have hk : 0 < r.K := by linarith only [r.size]
  have hp := (hf.2.1 x).count
  exact hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hN _) hk.le)

end Critical.Shield.Method.Vary
