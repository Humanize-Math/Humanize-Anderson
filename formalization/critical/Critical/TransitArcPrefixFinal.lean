import Critical.TransitArcPrefixCharges
import Critical.FastGrowthTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixFinalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time


open Meter.Trace.Growth
variable {E F G : ℕ → ℝ}

theorem finish_balance {u v : ℝ} {n : ℕ}
    (h : (∑ i ∈ Finset.range n, balance E F G i) + E n < K) :
    ∃ F' G' : ℕ → ℝ, (∀ i < n, F' i = F i ∧ G' i = G i) ∧
      0 < F' n ∧ 0 < G' n ∧ u ≤ (F' n)^2 ∧ v ≤ (F' n)^2 ∧
      ∑ i ∈ Finset.range (n+1), balance E F' G' i ≤ K := by
  let a := max 1 (max u v)
  have ha : 1 ≤ a := le_max_left _ _
  have hb : a ≤ a^2 := le_self_pow₀ ha (by norm_num)
  let f := fun t : ℝ => (∑ i ∈ Finset.range n, balance E F G i) + debit (E n) a t
  have hf : Continuous f := by unfold f debit; fun_prop
  have h₀ : f 0 < K := by simpa [f,debit] using h
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 from self_mem_nhdsWithin).and
    ((hf.continuousAt.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds)).exists
  let F' := fun i => if i = n then a else F i
  let G' := fun i => if i = n then t else G i
  have he (i) (hi : i < n) : F' i = F i ∧ G' i = G i := by
    simp [F',G',hi.ne]
  refine ⟨F',G',he,?_,?_,?_,?_,?_⟩
  · simpa only [F',if_true] using zero_lt_one.trans_le ha
  · simpa only [G',if_true] using (show 0 < t from ht)
  · simpa only [F',if_true] using
      (show u ≤ a^2 from ((le_max_left u v).trans (le_max_right _ _)).trans hb)
  · simpa only [F',if_true] using
      (show v ≤ a^2 from ((le_max_right u v).trans (le_max_right _ _)).trans hb)
  have hx : ∑ i ∈ Finset.range n, balance E F' G' i =
      ∑ i ∈ Finset.range n, balance E F G i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := he i (Finset.mem_range.mp hi)
    rw [balance,h₁,h₂,balance]
  rw [Finset.sum_range_succ,hx,balance,show F' n = a by simp [F'],show G' n = t by simp [G']]
  exact hu.le

end Gauge
end Critical.Shield.Method.Vary
