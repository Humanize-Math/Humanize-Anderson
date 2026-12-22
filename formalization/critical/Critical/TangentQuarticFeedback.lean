import Critical.TangentQuarticDispatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticJointFeedbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance quarticJointFeedbackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance quarticJointFeedbackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}


variable {D' α I T q₀ ρ : ℝ}

theorem PlaneCost.short_init (c : h.PlaneCost π K U V S) (hd : ‖d‖ ≤ 1)
    (hz : h.frozenNoise π 0 z d = perturbing (h.seedSheet π d))
    {hj : j < s.grid.k} (p : h.DualPanel hj z M C D' F) :
    Spatial.Gate.energy (h.incoming π z d j)/τ ≤ initialPrice s C U S F := by
  have ht := s.grid.pos (j+1)
  have he := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans c.delay
  have hg := responseGain_nonneg m
  have hf := p.full.nonneg
  have hh := jitter_nonneg
  have hu := c.nonneg.1
  obtain ⟨hb,hn⟩ := c.bare_size hd
  unfold incoming initialPrice
  rw [hz,← restricted_all]
  refine (div_le_div_of_nonneg_right (restricted_add _ _ _) ht.le).trans ?_
  rw [restricted_all,restricted_all,add_div]
  refine add_le_add ((p.initial_block c.probes _).trans (add_le_add
    (mul_le_mul_of_nonneg_left hb (by unfold seedFactor; positivity)) ?_)) ?_
  · rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hf)
      (by positivity)) he (by positivity) (by positivity)
  · exact (h.jitter_energy (j:=j) π z d).trans
      ((mul_le_of_le_one_right (by positivity) (c.unit_le _ hd)).trans
        (mul_le_of_le_one_right hh (inv_le_one_of_one_le₀ c.one)))

theorem dual_feedback (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (hk : k ≤ s.grid.k) (hp : RateProbes s K)
    (hq : 1 ≤ q₀) (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hsmall : D'^2*α ≤ ρ) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (hg : FeedbackGain s C k J*k*(blockFactor s C*ρ) ≤ 1/2) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ α →
      (∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z M C D' F) →
      ∀ d : H, (∀ j < k, Spatial.Gate.energy (h.incoming π z d j) / s.grid.t (j+1) ≤ I) →
      (∀ j < k, ∀ i < j, remainderCost s F i j (h.incidence π i z d) ≤ T) →
      ∀ j < k, Spatial.Gate.energy (h.incidence π j z d) / s.grid.t (j+1) ≤
        2*FeedbackGain s C k J*(I+k*T) := by
  filter_upwards [h.measured_components π hk] with z hz
  intro hs ha hb d hu hv
  have ht (i : ℕ) (_hi : i < k) : 0 < diameterAt s i := s.grid.pos (i+1)
  have he (i j : ℕ) (hi : i < j) (hj : j < k) : diameterAt s i ≤ diameterAt s j :=
    s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk)
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  have hl (j : ℕ) (hj : j < k) : h.feasible z q₀ (J+1) j = Set.univ :=
    ha.1.closed hq hd (fun t ht' => (ht t ht').le) he hj
  have hc := block_nonneg s C
  have hw := wide_nonneg s
  refine Spatial.Gate.solve (h.feasible z q₀) (mul_nonneg hc hw) (mul_nonneg hc hρ) hI hT ht
    (fun _ _ => rfl) hl (V:=fun i j => h.fed z i j (h.incidence π i z d)) (U:=h.incoming π z d)
    (Q:=fun j => h.incidence π j z d) (hz hs d) hu ?_ hg
  intro n j hj i hi
  exact (hb j hj).dispatch hp hi _ n hρ hα hsmall
    (fun hr => (ha.2 j hj i hi hr).support (h.incidence_silent π i z d)) (hv j hj i hi)

theorem PlaneCost.short_ledger {D : ℝ}
    (c : h.PlaneCost π K U V S) (hk : k ≤ s.grid.k)
    (hq : 1 ≤ q₀) (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hsmall : D'^2*α ≤ ρ) (hf : 0 ≤ F)
    (hg : FeedbackGain s C k J*k*(blockFactor s C*ρ) ≤ 1/2)
    (hd : 2*FeedbackGain s C k J*(initialPrice s C U S F+k*markPrice m K U V S F) ≤ D) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ α →
      (∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z M C D' F) →
      h.EnergyBound π k D z := by
  obtain ⟨hu,hv,hs⟩ := c.nonneg
  have he := q.setup.nonneg
  have ht := motionFactor_nn m K hv hu
  have hu' := responseGain_nonneg m
  have hI : 0 ≤ initialPrice s C U S F := by
    have := jitter_nonneg
    unfold initialPrice seedFactor
    positivity
  have hT : 0 ≤ markPrice m K U V S F := by unfold markPrice; positivity
  filter_upwards [h.dual_feedback π hk c.probes hq hρ hα hsmall hI hT hg (M:=M),
    h.telescope_noise π hk,h.seedSheet_version π] with z hz hy hy'
  intro hx hh hb d hn
  have hE := hz hx hh hb d (fun i hi => c.short_init hn (hy' hx.1 d) (hb i hi))
    (fun l hl i hi => c.mark_cost hi (hl.trans_le hk) hn hf)
  exact ⟨(c.bare_size hn).1,fun i hi => (div_le_iff₀ (s.grid.pos _)).mp ((hE i hi).trans hd),
    hy hx d⟩

end Room
end Gauge
end Critical.Shield.Method.Vary


