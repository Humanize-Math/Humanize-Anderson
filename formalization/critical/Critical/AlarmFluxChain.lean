import Critical.AlarmFluxArc
import Critical.AlarmFluxMask

/-! Telescoping between an arbitrary point of a mesoscopic or
microscopic arc and the pre-change observation. The final insertion
is excluded from the sum. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


def left (b : Visit (law P : Measure (Space Ω)) scope) (i : ℕ) (u : ℝ) (k : ℕ) :=
  if k = i then u else tick b k

def total (b : Visit (law P : Measure (Space Ω)) scope) (i j : ℕ)
    (mode : Bool) (u : ℝ) (ω : Space Ω) (f g : UnitTorusL2) :=
  (∑ k ∈ Finset.Ico i (j+1), arc b k mode (left b i u k) ω f g) +
    ∑ k ∈ Finset.Ico i j, pair f g (jump b k mode ω)

theorem chain (hr : b.p.Origin W φ L B) {i : ℕ} (hi : i ≤ j) (hj : j ≤ b.j)
    (hu : u ∈ Icc (tick b i) (tick b (i+1))) (ω : Space Ω)
    (mode : Bool) (f g : UnitTorusL2) :
    total b i j mode u ω f g =
      pair f g (field b j mode (tick b (j+1)) ω) - pair f g (field b i mode u ω) := by
  induction j, hi using Nat.le_induction with
  | base =>
    rw [total,Finset.sum_Ico_succ_top (le_refl i)]
    simp only [Finset.Ico_self,Finset.sum_empty,zero_add,add_zero,left,if_true]
    exact arc_eq hr hj hu ω mode f g
  | succ j hij ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    unfold total at hh ⊢
    rw [Finset.sum_Ico_succ_top hij,Finset.sum_Ico_succ_top (hij.trans (Nat.le_succ j)),
      add_add_add_comm,hh,left,
      if_neg (Nat.ne_of_gt (Nat.lt_succ_of_le hij)),
      arc_eq hr hj ⟨le_rfl,ordered hj⟩ ω mode f g,jump,map_sub]
    abel

theorem retained_start (r : b.Retained) :
    Real.log (Real.sqrt b.cut) ∈ Icc (tick b r.k) (tick b (r.k+1)) :=
  ⟨Real.log_le_log (Real.sqrt_pos.mpr (b.p.r.pos _)) (Real.sqrt_le_sqrt r.start),
    Real.log_le_log (Real.sqrt_pos.mpr b.positive) (Real.sqrt_le_sqrt r.next.le)⟩

theorem observed_chain (hr : b.p.Origin W φ L B) (d : ℕ)
    {i : ℕ} (hi : i ≤ b.j-d) (hu : u ∈ Icc (tick b i) (tick b (i+1)))
    {α : ℝ} (ha : 0 < α) (ω : Space Ω) (f g : EuclideanRealL2) :
    let F := input b d ha ω g
    let G := input b d ha ω f
    ⟪b.observedAt d ha ω f,g⟫_ℝ = b.time * pair F G (field b i false u ω) +
      b.time * total b i (b.j-d) false u ω F G := by
  intro F G
  rw [observed hr d ha ω f g,chain hr hi (Nat.sub_le _ _) hu,mul_sub,add_sub_cancel]
  rfl

theorem marked_chain (hr : b.p.Origin W φ L B) (d : ℕ)
    {i : ℕ} (hi : i ≤ b.j-d) (hu : u ∈ Icc (tick b i) (tick b (i+1)))
    {α : ℝ} (ha : 0 < α) (ω : Space Ω) (f : EuclideanRealL2) :
    let F := input b d ha ω f
    b.markedAt d ha f ω = pair F F (field b i true u ω) +
      total b i (b.j-d) true u ω F F := by
  intro F
  rw [marked hr d ha ω f,chain hr hi (Nat.sub_le _ _) hu,add_sub_cancel]
  rfl

end Flux
end Critical.Shield.Alarm

