import Critical.TransitArcDropOutput
import Critical.TransitArcDropLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropGrowthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)



variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

open Meter.Drop

private theorem raw_cost (d : GridDrop.Rates β C Z θ₁) (hc : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ N in atTop,
      regionalCost (A^2) (Real.exp (C*N)*Real.exp (-(θ₁/16)*(Z*N))) A (Z*N) (θ₁/16) ≤
        (GridDrop.envelope β N)^2 := by
  let L := 2*A^2*(2*Z+1)^4+4*A*packing (θ₁/16)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4:ℕ) : ℝ) (β/16)
    (div_pos d.positive (by norm_num))).const_mul L
  rw [mul_zero] at ht
  have hh : ∀ᶠ N : ℝ in atTop, L*(N^4*Real.exp (-(β/16*N))) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with N h hN
  have hn := zero_le_one.trans hN
  have hz := d.sep
  have he : Real.exp (C*N)*Real.exp (-(θ₁/16)*(Z*N)) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_right d.spare hn,mul_nonneg hc hn,mul_nonneg d.positive.le hn]
  have hw := pow_le_pow_left₀ (by positivity)
    (show 2*(Z*N)+1 ≤ (2*Z+1)*N by linarith only [hN]) 4
  have h₁ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*A^2)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he.trans (one_le_pow₀ hN (n:=4))) (by positivity : 0 ≤ 4*A))
    (packing_nonneg (θ₁/16))
  have h₃ : L*N^4 ≤ (GridDrop.envelope β N)^2 := by
    rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at h
    unfold GridDrop.envelope
    rw [← Real.exp_nat_mul]
    push_cast
    exact h.trans_eq (by congr 1;ring)
  exact (add_le_add h₁ h₂).trans ((le_of_eq (by unfold L;ring : _ = L*N^4)).trans h₃)

variable {n τ : ℝ}
private theorem raw_error (hd : 0 < δ) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (ht : Real.exp (-6*n) ≤ τ) (κ : ℝ) :
    outputError δ κ (K/τ) ≤ outputError δ κ K * Real.exp (12*n) := by
  let e := Real.exp (6*n)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have he' : Real.exp (-6*n) = e⁻¹ := by rw [neg_mul,Real.exp_neg]
  have hp := (Real.exp_pos _).trans_le ht
  have hh : K/τ ≤ K*e := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [he'] at ht
    exact (inv_anti₀ (by unfold e; positivity) ht).trans_eq (inv_inv e)
  have h₁ := add_le_add hh hh
  have h₂ : 1+K/τ/δ ≤ e + K*e/δ := add_le_add he (div_le_div_of_nonneg_right hh hd.le)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by unfold e; positivity)
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by norm_num : (0:ℝ) ≤ 32)
    (remote_nonneg hd κ 1))).trans_eq ?_
  rw [show Real.exp (12*n) = e*e by unfold e; rw [← Real.exp_add]; congr 1; ring]
  unfold outputError
  ring

structure RawWindow (q : Plan β) (N C Z θ₁ κ : ℝ) : Prop where
  size : outputError (β/2) κ q.setup.potential ≤ Real.exp N
  cost : let A := outputSize (β/2) κ
         regionalCost (A^2) (Real.exp (C*N)*Real.exp (-(θ₁/16)*(Z*N))) A (Z*N) (θ₁/16) ≤
           (GridDrop.envelope β N)^2

theorem CrossRange.raw (h : CrossRange m φ B κ d) :
    ∀ᶠ N in atTop, RawWindow q N C Z θ₁ κ := by
  have ha : 0 ≤ outputSize (β/2) κ := by
    have := greenCost_nonneg (half_pos q.beta) κ 1
    unfold outputSize
    positivity
  filter_upwards [Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (outputError (β/2) κ q.setup.potential)),
    raw_cost d (by linarith only [h.size]) ha] with N h₁ h₂
  exact ⟨h₁,h₂⟩

theorem ordinary_error (hh : CrossRange m φ B κ d) (h : CrossWindow q B N C κ)
    (hr : RawWindow q N C Z θ₁ κ) :
    outputError (β/2) κ (q.setup.potential/s.startTime) ≤ Real.exp (C*N) := by
  have ht : Real.exp (-6*N) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb h.onset
      (by rw [record_length]; linarith only [s.pos])
  refine (raw_error (half_pos q.beta) q.setup.bound s.pos.le ht κ).trans
    ((mul_le_mul_of_nonneg_right hr.size (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hh.size s.pos.le]

end Gauge
end Critical.Shield.Method.Vary
