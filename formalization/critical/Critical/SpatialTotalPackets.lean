import Critical.SpatialPackets

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalPacketsF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalPacketsP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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

abbrev Depth := {n : ℝ // 1 ≤ n}

theorem depth_pos (ζ₀ : Depth) : 0 < ζ₀.val := lt_of_lt_of_le zero_lt_one ζ₀.property

variable {ζ₀ : Depth}

def Bounds (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (x : UnitTorus) (s κ c : ℝ) (E : Set (Space Ω)) :=
  ∀ A, Reads Wn φ a x (κ*s) A →
    (supply P).real (E ∩ A) ≤ Real.exp (-c*a.i.length)*(supply P).real A +
      Real.exp (-(48*ζ₀.val)*a.i.length)

def Packets (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (T K κ c : ℝ)
    (G : Space Ω → UnitTorus → ℕ → Prop) : Prop :=
  ∀ x : UnitTorus, ∀ i, a.τ ≤ quarterTime T i →
    let s := stepRadius T i
    ∃ E, Reads Wn φ a x (K*s) E ∧ Bounds ζ₀ Wn φ a x s κ c E ∧
      ∀ y, dist y x ≤ s → ∀ z, G z y i → z ∈ E

theorem Packets.few (p : Packets ζ₀ Wn φ a T K κ c G)
    (ht : T ≤ 0) (hτ : Real.exp (-6*a.i.length) ≤ a.τ) (hm : 1 ≤ a.i.length)
    (hc : 0 < c) (hk : (separationCount (c/ζ₀.val):ℝ) ≤ a.i.length)
    (hl : ∀ z x i, G z x i → a.τ ≤ quarterTime T i)
    (hs : ∀ i j : ℕ, i+h < j → K*stepRadius T j ≤ κ*stepRadius T i) :
    Few (supply P) G (ζ₀.val*a.i.length) (limitCount h (c/ζ₀.val)) := by
  have hp := depth_pos ζ₀
  have ha := a.i.length_pos.le
  have he : a.i.length ≤ ζ₀.val*a.i.length := le_mul_of_one_le_left ha ζ₀.property
  refine Majorized.few ?_ ht ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left he (by norm_num : (-6:ℝ)≤0))).trans hτ)
    (hm.trans he) (div_pos hc hp) (hk.trans he) hl
  intro x
  have he (i : ℕ) : ∃ E, a.τ ≤ quarterTime T i →
      Reads Wn φ a x (K*stepRadius T i) E ∧ Bounds ζ₀ Wn φ a x (stepRadius T i) κ c E ∧
      ∀ y, dist y x ≤ stepRadius T i → ∀ z, G z y i → z ∈ E := by
    by_cases h : a.τ ≤ quarterTime T i
    · obtain ⟨E,hE⟩ := p x i h
      exact ⟨E,fun _ => hE⟩
    exact ⟨∅,fun h' => (h h').elim⟩
  choose E hE using he
  refine ⟨E,?_,fun i hi => (hE i (Finset.mem_filter.mp hi).2).2.2⟩
  intro i hi t hsub hz hgap
  rw [show -(c/ζ₀.val)*(ζ₀.val*a.i.length) = -c*a.i.length by field_simp; ring,
    show -48 * (ζ₀.val*a.i.length) = -(48*ζ₀.val)*a.i.length by ring]
  refine (hE i (Finset.mem_filter.mp hi).2).2.1 _ (reads_inter hz ?_)
  intro j hj
  exact (hE j (Finset.mem_filter.mp (hsub hj)).2).1.mono (hs i j (hgap _ hj))


end Critical.Shield.Spatial.Deep

