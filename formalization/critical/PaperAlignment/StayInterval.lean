import PaperAlignment.StayRadii

/-! Relate the mesh interval to the common endpoints of each unit strip. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β A₁ B : ℝ} (q : Plan β) (m : Method q.setup)
  {i : Cutoff} {n : ℕ}

def startRadius (B : ℝ) (n : ℕ) :=
  Real.exp (-(n:ℝ)-1) / Real.sqrt (8*((2+1)+B+1))

theorem strip_coverage (hβ : 0 < β) (hn : 1 ≤ n)
    (hi : i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ)) {α : ℝ} (ha : 2*β ≤ α) :
    Set.Icc (startRadius B n) (Real.exp (-α*n)) ⊆
      Set.Icc (Real.sqrt (micro (2+1) B i)) (Real.exp (-β*i.length)) := by
  intro s hs
  constructor
  · have hf : (n:ℝ) ≤ (⌊i.length⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_floor hi.1 : n ≤ ⌊i.length⌋₊)
    refine le_trans ?_ hs.1
    rw [micro,Real.sqrt_div (Real.exp_pos _).le,startRadius]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [hf]
  refine hs.2.trans (Real.exp_le_exp.mpr ?_)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left hi.2 hβ.le,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left hn' hβ.le]

def StripCap (B A₁ : ℝ) (i : Cutoff) (c : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (n : ℕ) (α : ℝ) : Prop :=
  ∃ hn : 0 < (⌊i.length⌋₊:ℝ),
    Nonempty (Mesh q.setup i.length (micro (2+1) B i)) ∧
    ∀ r : Mesh q.setup i.length (micro (2+1) B i),
      let a := Alarm.physical W φ m (2+1) B i.length i c
        (i.y*Real.sqrt G.det/i.length - 1) hG hn r
      let g := coupling i.strength i.ε
      let I := Set.Icc (startRadius B n) (Real.exp (-α*n))
      (∀ s ∈ I, (∃ j ≤ r.k, Real.log s ∈ r.arc j) ∧
        ∀ j ≤ r.k, Real.log s ∈ r.arc j → |physicalHeight a P j s| < A₁*g^2/100) ∧
      (∀ j < r.k, let s := Real.sqrt (r.t (j+1))
        s ∈ I → |physicalHeight a P j s| < A₁*g^2/100 ∧ |physicalHeight a P (j+1) s| < A₁*g^2/100)

variable {W φ q m}

theorem PhysicalCap.strip (hn : 1 ≤ n)
    (hi : i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ)) {α : ℝ} (ha : 2*β ≤ α)
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {c : ℝ}
    (h : PhysicalCap (β:=β) W φ q m B A₁ i c hG) :
    StripCap W φ q m B A₁ i c hG n α := by
  obtain ⟨hl,hm,hh⟩ := h
  refine ⟨hl,hm,fun r => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh r
  exact ⟨fun s hs => h₁ s (strip_coverage q.beta hn hi ha hs),
    fun j hj _ => h₂ j hj⟩

end Critical.Shield.Method

