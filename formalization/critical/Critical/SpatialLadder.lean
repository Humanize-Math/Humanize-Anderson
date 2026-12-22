import Critical.SpatialInserted

/-! The first step starts at the prescribed interior radius.
Thereafter the radii are the actual mesh endpoints. The final
short step does not enter the lower growth estimate. -/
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

variable {r₀ : Mesh q.setup N τ} {k : ℕ}

structure Ladder (r₀ : Mesh q.setup N τ) (k : ℕ) (w : ℝ) : Prop where
  large : 1 ≤ N
  positive : 0 < w
  level : k < r₀.k
  before : r₀.t k ≤ (N^(1/50:ℝ)*w)^2
  after : (N^(1/50:ℝ)*w)^2 < r₀.t (k+1)

def radius (r₀ : Mesh q.setup N τ) (k : ℕ) (w : ℝ) (i : ℕ) :=
  if i = 0 then N^(1/50:ℝ)*w else Real.sqrt (r₀.t (k+i))

def growth (q : Plan β) := Real.sqrt (1+q.setup.g)

theorem growth_large (q : Plan β) : 1 < growth q := by
  apply (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
  rw [one_pow,Real.sq_sqrt (by linarith only [q.setup.ratio])]
  linarith only [q.setup.ratio]

namespace Ladder
variable (h : Ladder r₀ k w)
include h

theorem pos (i : ℕ) : 0 < radius r₀ k w i := by
  have hn := zero_lt_one.trans_le h.large
  have hw := h.positive
  unfold radius
  split
  · positivity
  · exact Real.sqrt_pos.mpr (r₀.pos _)

theorem lower (i : ℕ) : r₀.t (k+i) ≤ radius r₀ k w i ^ 2 := by
  unfold radius
  split
  · subst i
    exact h.before
  · exact (Real.sq_sqrt (r₀.pos _).le).ge

theorem upper (hi : k+i < r₀.k) : radius r₀ k w i ^ 2 ≤ r₀.t (k+i+1) := by
  unfold radius
  split
  · subst i
    exact h.after.le
  · rw [Real.sq_sqrt (r₀.pos _).le]
    exact (r₀.step _ hi).1

theorem next_sq (i : ℕ) : radius r₀ k w (i+1)^2 = r₀.t (k+i+1) := by
  have _ := h.positive
  simp only [radius,Nat.succ_ne_zero,if_false,Real.sq_sqrt (r₀.pos _).le,Nat.add_assoc]

theorem ratio (hi : k+i < r₀.k) :
    radius r₀ k w i ≤ radius r₀ k w (i+1) ∧
    radius r₀ k w (i+1)^2 ≤ 2*radius r₀ k w i ^ 2 := by
  rw [← sq_le_sq₀ (h.pos _).le (h.pos _).le,h.next_sq]
  exact ⟨h.upper hi, ((r₀.drift _ hi).2.trans
    (mul_le_mul (by linarith only [q.setup.small]) (h.lower i) (r₀.pos _).le
      (by norm_num)))⟩

theorem stretch (hi : k+i ≤ r₀.k) : N^(1/50:ℝ) ≤ radius r₀ k w i / w := by
  rw [le_div_iff₀ h.positive]
  induction i with
  | zero => simp [radius]
  | succ i ih =>
    have hh : k+i < r₀.k := by omega
    exact (ih hh.le).trans (h.ratio hh).1

theorem test (hi : k+i ≤ r₀.k) : w ≤ radius r₀ k w i := by
  have h₀ := (Real.one_le_rpow h.large (by norm_num : (0:ℝ) ≤ 1/50)).trans (h.stretch hi)
  exact (one_le_div h.positive).mp h₀

theorem only_full (hi : k+(i+1) < r₀.k) (hn : i ≠ 0) :
    radius r₀ k w (i+1) = growth q*radius r₀ k w i := by
  have hg := zero_lt_one.trans (growth_large q)
  apply (sq_eq_sq₀ (h.pos _).le (mul_pos hg (h.pos _)).le).mp
  rw [h.next_sq,mul_pow,growth,Real.sq_sqrt (by linarith only [q.setup.ratio]),
    radius,if_neg hn,Real.sq_sqrt (r₀.pos _).le,r₀.full _ (by omega : k+i+1 < r₀.k)]

theorem geo (hi : k+i < r₀.k) :
    N^(1/50:ℝ) / (radius r₀ k w i / w) ≤ growth q * (growth q)⁻¹ ^ i := by
  have hg := growth_large q
  have hh := zero_lt_one.trans hg
  have hn := zero_lt_one.trans_le h.large
  have hw := h.positive
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (div_le_one_of_le₀ (h.stretch hi.le) (div_pos (h.pos _) hw).le).trans hg.le
  | succ i ih =>
    by_cases hz : i = 0
    · have h₀ := div_le_one_of_le₀ (h.stretch hi.le) (div_pos (h.pos _) hw).le
      rw [hz] at h₀ ⊢
      simpa only [zero_add,pow_one,mul_inv_cancel₀ hh.ne'] using h₀
    rw [h.only_full hi hz,pow_succ,← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (ih (by omega)) (inv_nonneg.mpr hh.le))
    have := h.pos i
    field_simp
    ring

theorem arc (hi : k+i ≤ r₀.k) :
    Real.log (radius r₀ k w i) ∈ r₀.arc (k+i) := by
  constructor
  · rw [Mesh.logPoint,min_eq_left hi]
    exact Real.log_le_log (Real.sqrt_pos.mpr (r₀.pos _))
      (Real.sqrt_le_iff.mpr ⟨(h.pos _).le,h.lower _⟩)
  · apply Real.log_le_log (h.pos _)
    rcases hi.eq_or_lt with he|hl
    · have hn : i ≠ 0 := by have := h.level; omega
      rw [min_eq_right (by omega : r₀.k ≤ k+i+1),← he,radius,if_neg hn]
    rw [min_eq_left hl]
    exact (Real.le_sqrt (h.pos _).le (r₀.pos _).le).mpr (h.upper hl)

end Ladder
end Critical.Shield.Spatial
