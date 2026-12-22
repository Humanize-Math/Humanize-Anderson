import Critical.SpatialPaired

/-! The terminal face contains one new insertion. Every sufficiently fine
dyadic test uses the same prefix as on the preceding closed arc, and
the single additional mask is too coarse to affect that test. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

open Classical
variable {γ : ℝ}

theorem delayed_last (hi : ⌈3*K⌉₊ ≤ i) :
    K*stepRadius T i ^ 2 < Real.exp (2*T) := by
  have hh : 3*K < (4:ℝ)^(i+1) := by
    refine lt_of_le_of_lt ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi)) ?_
    have ht : i < 4^(i+1) := (Nat.lt_two_pow_self).trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) i).trans
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ i)))
    exact_mod_cast ht
  rw [step_sq,quarterTime,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left hh (Real.exp_pos (2*T)))

theorem exception_earlier (hK : 1 ≤ K) (hi : ⌈3*K⌉₊ ≤ i)
    (ht : Real.exp (2*T) = a.r.t (j+1))
    (h : exception a W₀ (j+1) T b γ d K z x i) :
    exception a W₀ j T b γ d K z x i := by
  have hp := delayed_last (T := T) hi
  rw [ht] at hp
  have hs : stepRadius T i ^ 2 < a.r.t (j+1) :=
    (le_mul_of_one_le_left (sq_nonneg _) hK).trans_lt hp
  obtain ⟨hb,h⟩ := h
  have hh : lastAt a.r (j+1) (stepRadius T i ^ 2) = lastAt a.r j (stepRadius T i ^ 2) := by
    unfold lastAt
    rw [Nat.findGreatest_succ,if_neg (not_le_of_gt hs)]
  refine ⟨hb,?_⟩
  rcases h with ⟨y,u,h₁,h₂,h₃⟩ | ⟨l,hl,h₁,h₂,h₃⟩
  · rw [hh] at h₁
    exact .inl ⟨y,u,h₁,h₂,h₃⟩
  · have hl' : l ≠ j := by rintro rfl; exact not_le_of_gt hp h₂
    exact .inr ⟨l,by omega,h₁,h₂,h₃⟩

theorem Rare.up (h : Rare a W₀ j T b γ d K H) (hK : 1 ≤ K)
    (ht : Real.exp (2*T) = a.r.t (j+1)) :
    Rare a W₀ (j+1) T b γ d K (H+⌈3*K⌉₊) := by
  obtain ⟨E,hE,hp,hh⟩ := h
  refine ⟨E,hE,hp,?_⟩
  intro z hz n x
  let f (l : ℕ) := (Finset.range n).filter (exception a W₀ l T b γ d K z x)
  have he : f (j+1) ⊆ f j ∪ Finset.range ⌈3*K⌉₊ := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    by_cases h : ⌈3*K⌉₊ ≤ i
    · exact Finset.mem_union.mpr (.inl
        (Finset.mem_filter.mpr ⟨hi,exception_earlier hK h ht he⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr (lt_of_not_ge h)))
  have hb := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hb
  refine le_trans (Nat.cast_le.mpr hb) ?_
  rw [Nat.cast_add]
  exact add_le_add (hh z hz n x) le_rfl

theorem Rare.pad (h : Rare a W₀ j T b γ d K H) :
    Rare a W₀ j T b γ d K (H+⌈3*K⌉₊) := by
  obtain ⟨E,hE,hp,hh⟩ := h
  exact ⟨E,hE,hp,fun z hz n x => (hh z hz n x).trans (le_add_of_nonneg_right (by positivity))⟩

end Critical.Shield.Spatial
