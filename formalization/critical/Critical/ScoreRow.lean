import Critical.ScoreEscape

/-! Selection is performed in the original probability space, on
finite rectangles of the marked and unmarked observations. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

structure Row (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Seed.Plan β) (L B : ℝ) where
  m : Method q.setup
  scope : Course (Space Ω) m → Prop
  v : Visit (law P : Measure (Space Ω)) scope
  h : v.p.Origin W φ L B

namespace Row
variable (a : Row W φ q L B)

def spot (z : Space Ω) : Spot W φ q L B := ⟨a.m,a.scope,a.v,a.h,z⟩

def len := a.v.p.i.length

def failures (H : ℝ) : Set (Space Ω) := {z | (a.spot z).silent H}

def excess (ha : 0 < α) (c : ℝ) (k : RareWeakPDETest) (j : ℕ) (z : Space Ω) :=
  max |(a.spot z).marks ha k.asLp j - c*‖k.asLp‖^2| ((a.spot z).observation ha k.asLp j)

def Paid (ha : 0 < α) (J T : ℝ) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (n : ℕ) (ε : ℝ) : Prop :=
  ∃ c ∈ Icc (0:ℝ) J, ∀ i ≤ n, ∀ j ≤ n, j+1 ≤ a.v.j → ((law P : Measure (Space Ω))).real
    {z | E i j + ε < a.excess ha c (l.probe i) j z} ≤ Real.exp (-((T+1)*a.len))

theorem choose {ha : 0 < α} {J T H : ℝ} {l : Direct.List} {E : ℕ → ℕ → ℝ}
    {n : ℕ} {ε : ℝ} (h : a.Paid ha J T l E n ε) (hn : ((n:ℝ)+1)^2 ≤ a.len)
    (hf : Real.exp (-(T*a.len)) < ((law P : Measure (Space Ω))).real (a.failures H)) :
    ∃ c ∈ Icc (0:ℝ) J, ∃ z ∈ a.failures H,
      ∀ i ≤ n, ∀ j ≤ n, j+1 ≤ a.v.j → a.excess ha c (l.probe i) j z ≤ E i j + ε := by
  classical
  obtain ⟨c,hc,h⟩ := h
  let bad (i j : Fin (n+1)) :=
    {z | j.val+1 ≤ a.v.j ∧ E i j + ε < a.excess ha c (l.probe i) j z}
  let μ := (law P : Measure (Space Ω))
  let R := Real.exp (-((T+1)*a.len))
  have hs (i : Fin (n+1)) : μ.real (⋃ j, bad i j) ≤ (n+1:ℝ)*R := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (g := fun _ => R) fun j _ => ?_).trans_eq ?_)
    · by_cases hj : j.val+1 ≤ a.v.j
      · refine (measureReal_mono ?_).trans
          (h _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt) hj)
        exact fun _ hz => hz.2
      · rw [show bad i j = ∅ by ext; simp [bad,hj],measureReal_empty]
        exact (Real.exp_pos _).le
    · simp
  have ht : μ.real (⋃ i, ⋃ j, bad i j) ≤ ((n:ℝ)+1)^2*R := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)).trans_eq ?_)
    simp [sq,mul_assoc]
  have hu : ((n:ℝ)+1)^2*R ≤ Real.exp (-(T*a.len)) := by
    refine (mul_le_mul_of_nonneg_right (hn.trans (le_trans
      (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp a.len)))
      (by unfold R; positivity : 0 ≤ R)).trans_eq ?_
    unfold R
    rw [←Real.exp_add]
    congr 1
    ring
  refine ⟨c,hc,?_⟩
  by_contra! hfail
  refine (not_le.mpr hf) ((measureReal_mono ?_).trans (ht.trans hu))
  intro z hz
  obtain ⟨i,hi,j,hj,he⟩ := hfail z hz
  exact mem_iUnion₂.mpr ⟨⟨i,Nat.lt_succ.mpr hi⟩,⟨j,Nat.lt_succ.mpr hj⟩,he⟩

end Row
end Critical.Shield.Alarm.Selection

