import Critical.SpatialReads

/-! The finite list estimate from a local comparison at one scale. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}

variable {G : Space Ω → UnitTorus → ℕ → Prop}

theorem steps (T : ℝ) (i h : ℕ) :
    (2:ℝ)^h * stepRadius T (i+h) = stepRadius T i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,Nat.add_succ,mul_assoc,mul_comm (2:ℝ),step_half,ih]

theorem steps_separate (K : ℝ) (hk : 0 < κ) :
    ∃ h : ℕ, ∀ T : ℝ, ∀ i j : ℕ, i+h < j → K*stepRadius T j ≤ κ*stepRadius T i := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (K/κ) (by norm_num : (1:ℝ) < 2)
  refine ⟨h,fun T i j hj => ?_⟩
  have ht := step_pos T j
  rw [← div_le_iff₀' hk,mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (hh.le.trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show h ≤ j-i by omega))) ht.le).trans ?_
  simpa only [Nat.add_sub_of_le (show i ≤ j by omega)] using (steps T i (j-i)).le

def Bounds (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (x : UnitTorus) (s κ c : ℝ) (E : Set (Space Ω)) :=
  ∀ A, Reads Wn φ a x (κ*s) A →
    (supply P).real (E ∩ A) ≤ Real.exp (-c*a.i.length)*(supply P).real A +
      Real.exp (-48*a.i.length)

def Packets (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (T K κ c : ℝ)
    (G : Space Ω → UnitTorus → ℕ → Prop) : Prop :=
  ∀ x : UnitTorus, ∀ i, a.τ ≤ quarterTime T i →
    let s := stepRadius T i
    ∃ E, Reads Wn φ a x (K*s) E ∧ Bounds Wn φ a x s κ c E ∧
      ∀ y, dist y x ≤ s → ∀ z, G z y i → z ∈ E

theorem Packets.few (p : Packets Wn φ a T K κ c G)
    (ht : T ≤ 0) (hτ : Real.exp (-6*a.i.length) ≤ a.τ) (hm : 1 ≤ a.i.length)
    (hc : 0 < c) (hk : (separationCount c:ℝ) ≤ a.i.length)
    (hl : ∀ z x i, G z x i → a.τ ≤ quarterTime T i)
    (hs : ∀ i j : ℕ, i+h < j → K*stepRadius T j ≤ κ*stepRadius T i) :
    Few (supply P) G a.i.length (limitCount h c) := by
  refine Majorized.few ?_ ht hτ hm hc hk hl
  intro x
  have he (i : ℕ) : ∃ E, a.τ ≤ quarterTime T i →
      Reads Wn φ a x (K*stepRadius T i) E ∧ Bounds Wn φ a x (stepRadius T i) κ c E ∧
      ∀ y, dist y x ≤ stepRadius T i → ∀ z, G z y i → z ∈ E := by
    by_cases h : a.τ ≤ quarterTime T i
    · obtain ⟨E,hE⟩ := p x i h
      exact ⟨E,fun _ => hE⟩
    exact ⟨∅,fun h' => (h h').elim⟩
  choose E hE using he
  refine ⟨E,?_,fun i hi => (hE i (Finset.mem_filter.mp hi).2).2.2⟩
  intro i hi t hsub hz hgap
  refine (hE i (Finset.mem_filter.mp hi).2).2.1 _ (reads_inter hz ?_)
  intro j hj
  exact (hE j (Finset.mem_filter.mp (hsub hj)).2).1.mono (hs i j (hgap _ hj))

end Critical.Shield.Spatial
