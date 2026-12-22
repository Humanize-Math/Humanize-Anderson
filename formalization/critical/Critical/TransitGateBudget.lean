import Critical.TransitGateBack
import Critical.TransitGateInset
import Critical.RollingCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- A common charge for transport on a time interval and changes at its ends. -/
def GateBudget (β N V : ℝ) (r : Rules) : Prop :=
  cost r N ≤ V ∧ (∀ M ≥ N, Real.exp (-((β/2)*M)/60) ≤ V) ∧
  ∀ n : ℕ, (n:ℝ) ≤ r.K*N^5 → (n:ℝ)*(V*(N+1)) ≤ 1/32

/-- Keep the exponential margin when the number of grid changes
grows polynomially. Half the decay pays for the length and count. -/
theorem gate_budget_decay (r : Rules) (hp : 0 < β) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ρ < r.c) (hb : ρ < β/120) :
    ∀ᶠ N in atTop, ∃ V, GateBudget β N V r ∧
      ∀ n : ℕ, (n:ℝ) ≤ r.K*N^5 → (n:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32 := by
  let c := min r.c (β/120)
  have hc : 0 < c-ρ := sub_pos.mpr (lt_min hr hb)
  have hk : 1 ≤ r.K := by linarith only [r.size]
  have hK := zero_lt_one.trans_le hk
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(6:ℕ)) (c-ρ) hc).const_mul (2*r.K^2)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))] with N hn he
  have hN := zero_lt_one.trans_le hn
  have hm : 0 < Real.exp (-c*N) := Real.exp_pos _
  have hsum (n : ℕ) (h : (n:ℝ) ≤ r.K*N^5) :
      (n:ℝ)*(r.K*Real.exp (-c*N)*(N+1)) ≤ Real.exp (-ρ*N)/32 := by
    rw [Real.rpow_natCast] at he
    refine le_trans (mul_le_mul h
      (mul_le_mul_of_nonneg_left (show N+1 ≤ 2*N by linarith only [hn])
        (mul_nonneg hK.le hm.le)) (by positivity) (by positivity)) ?_
    have h' := mul_le_mul_of_nonneg_right he.le (Real.exp_pos (-ρ*N)).le
    rw [show -c*N = -(c-ρ)*N + -ρ*N by ring,Real.exp_add]
    linarith only [h']
  refine ⟨r.K*Real.exp (-c*N),⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le,?_,?_⟩,hsum⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hN.le
  · intro M hM
    apply le_trans _ (le_mul_of_one_le_left hm.le hk)
    rw [Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_right (show c ≤ β/120 from min_le_right _ _) hN.le
    linarith only [h₁,mul_le_mul_of_nonneg_left hM hp.le]
  · intro n h
    have hu := Real.exp_le_one_iff.mpr (show -ρ*N ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hρ.le) hN.le)
    exact (hsum n h).trans (by linarith only [hu])

theorem gate_budget (r : Rules) (hp : 0 < β) :
    ∀ᶠ N in atTop, ∃ V, GateBudget β N V r := by
  let c := min r.c (β/120)
  have hc : 0 < c := lt_min r.rate (by positivity)
  have hd := half_lt_self hc
  filter_upwards [gate_budget_decay r hp (half_pos hc)
    (hd.trans_le (min_le_left _ _)) (hd.trans_le (min_le_right _ _))] with N ⟨V,hV,_⟩
  exact ⟨V,hV⟩

theorem gate_variance {w w₀ : ℝ} (h : 0 < w) (h₀ : 0 < w₀)
    (hl : M ≤ 2*N) (hn : 0 ≤ N)
    (hw : |2*Real.pi^2/w-M| ≤ M/8) (hw₀ : |2*Real.pi^2/w₀-N| ≤ N/8) : w₀ ≤ 3*w := by
  have he : 2*Real.pi^2/w ≤ (2*Real.pi^2*3)/w₀ := by
    rw [mul_comm _ (3:ℝ),mul_div_assoc (3:ℝ)]
    linarith only [(abs_le.mp hw).2,(abs_le.mp hw₀).1,hl,hn]
  rw [div_le_div_iff₀ h h₀, mul_assoc (2*Real.pi^2)] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem gate_charge (hp : 0 < β) :
    ∀ᶠ N in atTop, ∀ {M w : ℝ}, 0 < M → M ≤ 2*N →
      |2*Real.pi^2/w - M| ≤ M/8 → Real.exp (-β*N)^2 ≤ w := by
  filter_upwards [Gauge.one_charge (K := 1) (show 0 < β*2 by positivity)] with N h
  intro M w he hl hw
  have hh := h he hl hw
  rw [sq,← Real.exp_add,show -β*N + -β*N = -(β*2)*N by ring]
  rwa [one_mul] at hh

end Critical.Shield.Method.Vary

