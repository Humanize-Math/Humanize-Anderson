import Critical.AlarmFaults

/-! Selection on a countable list of exceptions, each charged at a
strictly higher exponential rate. No uniformity of the onset of a
bound or of the vanishing errors is needed across this list. -/
noncomputable section
namespace Critical.Shield.Alarm
open Seed FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β M : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
    {v : ℕ → Visit μ scope}

def Paid (v : ℕ → Visit μ scope) (M : ℝ) (Y : ℕ → Z → ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
  ∃ c > rate M, ∀ᶠ n in atTop,
    μ {ω | b n + e n < ‖Y n ω‖} ≤ ENNReal.ofReal (Real.exp (-c*length v n))

namespace Faults

def Skips (a : Faults v M) (ρ : ℕ → ℕ) (ω : ℕ → Z) : Prop :=
  ∀ i, ∀ᶠ n in atTop, ω n ∉ a.bad i (ρ n)

theorem two (a b : Faults v M) : ∃ d : Faults v M, ∀ ρ ω,
    d.Skips ρ ω → a.Skips ρ ω ∧ b.Skips ρ ω := by
  let c (r : ℕ) := if (Nat.unpair r).1 = 0 then a else b
  let d : Faults v M := {
    bad k := (c k).bad (Nat.unpair k).2
    negligible k := (c k).negligible (Nat.unpair k).2 }
  refine ⟨d,fun ρ ω h => ⟨fun i => ?_,fun i => ?_⟩⟩
  · simpa only [d,c,Nat.unpair_pair,if_true] using h (Nat.pair 0 i)
  · simpa only [d,c,Nat.unpair_pair,one_ne_zero,if_false] using h (Nat.pair 1 i)

theorem collect {ι : Type} [Encodable ι] {H : ι → Prop}
    {X : ι → ℕ → Z → ℝ} {B : ι → ℕ → ℝ}
    (h : ∀ i, H i → Paid v M (X i) (B i)) :
    ∃ a : Faults v M, ∀ ρ ω, StrictMono ρ → a.Skips ρ ω → ∀ i, H i →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ‖X i (ρ n) (ω n)‖ ≤ B i (ρ n) + e n := by
  classical
  choose e he hh using fun i : {i // H i} => h i i.2
  let bad (i : {i // H i}) (n : ℕ) := {ω | B i n + e i n < ‖X i n ω‖}
  let test (j : ℕ) := (Encodable.decode (α := {i // H i}) j).elim
    (fun _ : ℕ => (∅ : Set Z)) bad
  have ht (j : ℕ) : ∃ c > rate M, ∀ᶠ n in atTop,
      μ (test j n) ≤ ENNReal.ofReal (Real.exp (-c*length v n)) := by
    unfold test
    cases Encodable.decode (α := {i // H i}) j with
    | none => exact (Faults.empty v M).negligible 0
    | some i => exact hh i
  refine ⟨⟨test,ht⟩,fun ρ ω hρ hω i hi => ?_⟩
  let r : {i // H i} := ⟨i,hi⟩
  refine ⟨e r ∘ ρ,(he r).comp hρ.tendsto_atTop,?_⟩
  filter_upwards [hω (Encodable.encode r)] with n hn
  change ω n ∉ test (Encodable.encode r) (ρ n) at hn
  unfold test at hn
  rw [Encodable.encodek] at hn
  exact le_of_not_gt hn

end Faults
end Critical.Shield.Alarm

