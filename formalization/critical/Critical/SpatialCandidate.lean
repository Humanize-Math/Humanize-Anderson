import Critical.SpatialSites

/-! The nearby mask tests use the tile centres of each original mesh
level. Their number is bounded by the number of levels times a
four-dimensional packing constant. -/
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


abbrev Address (a : Course (Space Ω) m) := Σ l : ℕ, Fin (a.r.tiles l).n

open Classical in
def choices (a : Course (Space Ω) m) (j : ℕ) (x : UnitTorus) (s K : ℝ) :
    Finset (Address a) :=
  ((Finset.range j).filter (fun l => s^2 ≤ a.r.t (l+1) ∧ a.r.t (l+1) ≤ K*s^2)).sigma
    (fun l => Finset.univ.filter (fun u => x ∈ Metric.ball ((a.r.tiles l).center u)
      ((K+3)*Real.sqrt (a.r.t (l+1)))))

theorem mem_choices (v : Address a) :
    v ∈ choices a j x s K ↔ v.1 < j ∧ s^2 ≤ a.r.t (v.1+1) ∧
      a.r.t (v.1+1) ≤ K*s^2 ∧
      dist x ((a.r.tiles v.1).center v.2) < (K+3)*Real.sqrt (a.r.t (v.1+1)) := by
  simp [choices,Metric.mem_ball,and_assoc]

theorem choices_size (hj : j ≤ a.r.k) (hK : 0 < K) (x : UnitTorus) (s : ℝ) :
    ((choices a j x s K).card:ℝ) ≤ a.r.k*(2*(K+3)+1)^4 := by
  classical
  rw [choices,Finset.card_sigma,Nat.cast_sum]
  refine (Finset.sum_le_sum (g := fun _ => (2*(K+3)+1)^4) ?_).trans ?_
  · intro l hl
    have hj' := (Finset.mem_range.mp (Finset.mem_filter.mp hl).1).trans_le hj
    have hw := Real.sqrt_pos.mpr (a.r.pos (l+1))
    have hu : Real.sqrt (a.r.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ hj'⟩
    have he := (a.r.tiles l).overlap hw hu (show 0 < K+3 by positivity) x
    simp only [Set.indicator,Finset.sum_boole] at he
    exact he
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hj))) (by positivity)

theorem choices_hit (hK : 0 < K) {z : Space Ω} {y : UnitTorus}
    (hy : dist y x ≤ stepRadius T i) (h : flagged a Wn j T K z y i) :
    ∃ v ∈ choices a j x (stepRadius T i) K,
      z ∈ (Reset.sheet Wn a ⌊a.i.length⌋₊ v.1).event v.2 := by
  obtain ⟨_,l,hl,hs,hu,u,h₁,h₂⟩ := h
  let v : Address a := ⟨l,(a.r.tiles l).label u⟩
  refine ⟨v,(mem_choices v).mpr ⟨hl,hs,hu,?_⟩,u,rfl,h₂⟩
  have hw := Real.sqrt_pos.mpr (a.r.pos (l+1))
  have hr := Real.le_sqrt_of_sq_le hs
  rw [dist_comm] at hy
  refine (dist_triangle x u ((a.r.tiles l).center ((a.r.tiles l).label u))).trans_lt ?_
  have h₃ := (dist_triangle x y u).trans (add_le_add hy h₁)
  change _ < (K+3)*Real.sqrt (a.r.t (l+1))
  linarith only [h₃,hr,mul_le_mul_of_nonneg_left hr hK.le,hw,(a.r.tiles l).near u]

theorem choices_read (hK : 0 < K) (hd : 0 < D) (hs : 0 < s) {v : Address a}
    (hv : v ∈ choices a j x s K)
    (he : Reads Wn φ a ((a.r.tiles v.1).center v.2) (D*Real.sqrt (a.r.t (v.1+1))) E) :
    Reads Wn φ a x ((D+K+3)*Real.sqrt K*s) E := by
  obtain ⟨_,_,hu,hx⟩ := (mem_choices v).mp hv
  have hw := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul hK.le,Real.sqrt_sq hs.le] at hw
  refine he.move ?_
  rw [dist_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D+K+3))
  linarith only [hx]

end Critical.Shield.Spatial
