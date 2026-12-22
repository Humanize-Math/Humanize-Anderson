import Critical.MeterFaceValues
import Critical.MeterClockDiscount

/-! No extra smoothness of the kinetic readings is needed to
compare different faces at the observation time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalFaceBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}

theorem effective_cube (hn : 4096 ≤ N) (hk : 64*K ≤ N)
    (hx : Trajectory.Body.Safe β J M x) (hm : N ≤ M)
    (hs : ∀ i l, |TwoLoop.Physical.diff (v.observedMean x j t) i l| ≤ (K/N)/2) :
    matrixCube (v.observedMatrix x j t) (1/32) := by
  have hc : matrixCube (Trajectory.Body.G x) (1/64) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hm]))))
  have hk' : K/N ≤ 1/64 := (div_le_iff₀ (by linarith only [hn])).mpr
    (by linarith only [hk])
  intro i l
  exact (abs_sub_le _ (Trajectory.Body.G x i l) _).trans
    ((add_le_add ((matrix_response hs i l).trans hk') (hc i l)).trans (by norm_num))

def FaceAgreement (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {M L : ℝ} (g : Gauge W φ m B M) {x : State},
    N ≤ M → M ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J M x →
    Through (g.sample x) P (-β*L) R →
    ∀ i < (g.sample x).r.k, ∀ j < (g.sample x).r.k,
      -N/100 ∈ (g.sample x).r.arc i → -N/100 ∈ (g.sample x).r.arc j →
      |g.observedClock x j (-N/100)-g.observedClock x i (-N/100)| ≤ H ∧
      ∀ k l, |g.observedMatrix x j (-N/100) k l-g.observedMatrix x i (-N/100) k l| ≤ H

theorem face_agreement (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ c X : ℝ, 0 < c ∧ ∀ {a : Trajectory.Rules}, X ≤ a.K → a.c ≤ c →
      ∀ᶠ N in atTop, ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N a →
      FaceAgreement W φ m B J R N (fieldCost a.K N a.c/8) := by
  obtain ⟨c,hc,he⟩ := face_values h hb hβ d
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  refine ⟨c/4,X,by positivity,?_⟩
  intro a hk ha
  filter_upwards [he,hX,clock_discount hc,eventually_ge_atTop (4096:ℝ),
    eventually_ge_atTop (64*a.K)] with N hp hs hd hn hk'
  intro R hg M L g x hM hL hN hx ht i ii j jj hi hj
  have hn' : 0 < N := by linarith only [hn]
  have hG := effective_cube hn hk' hx hM (hs hk hg g hM hL hN hx ht i ii hi)
  obtain ⟨hx',hv,hQ⟩ := hp hg g hM hL hN hx ht i ii j jj hi hj
  have hy' := (hp hg g hM hL hN hx ht i ii i ii hi hi).1
  have hbase : 1/(8*N) ≤ 1/(4*N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hn])
  have hfee : Real.exp (-(c/4*N)) ≤ fieldCost a.K N a.c/8 := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha hn'.le))) ?_
    rw [fieldCost,neg_mul]
    linarith only [mul_le_mul_of_nonneg_right a.size (Real.exp_pos (-(a.c*N))).le,
      Real.exp_pos (-(a.c*N))]
  refine ⟨?_,fun k l => (hQ k l).trans (hd.2.1.trans hfee)⟩
  have hh := clock_lipschitz hG hd.1 hQ (by positivity : 0 < 8*N)
    (hbase.trans hx') (hbase.trans hy') hv
  rw [observed_identity,observed_identity]
  unfold observedVar at hh
  exact hh.trans (hd.2.2.trans hfee)

end Gauge
end Critical.Shield.Method.Vary
