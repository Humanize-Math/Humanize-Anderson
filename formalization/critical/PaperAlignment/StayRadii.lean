import PaperAlignment.StayScan

/-! The cutoff cap in physical radii. The scalar aₛ is s² times the
expectation of the zero-mode matrix element of the effective potential. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L)

def physicalHeight {q : Plan β} {m : Method q.setup} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (s : ℝ) :=
  s^2 * ∫ z, Alarm.Kernel.constant (courseField a j (Real.log s)) z ∂supply P

theorem physicalHeight_log {q : Plan β} {m : Method q.setup} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) {s : ℝ} (hs : 0 < s) :
    physicalHeight a P j s = heightAt a P j (Real.log s) := by
  rw [physicalHeight,heightAt,Alarm.Mass.radiusTime,Real.exp_log hs]

theorem radius_segment {τ : ℝ} (r : Mesh q.setup N τ) {s : ℝ}
    (hs : s ∈ Set.Icc (Real.sqrt τ) (Real.exp (-β*N))) :
    0 < s ∧ ∃ j ≤ r.k, Real.log s ∈ r.arc j := by
  have ht : 0 < τ := r.start ▸ r.pos 0
  have hp := (Real.sqrt_pos.mpr ht).trans_le hs.1
  have h₀ : r.logPoint 0 ≤ Real.log s := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),r.start]
    exact Real.log_le_log (Real.sqrt_pos.mpr ht) hs.1
  have h₁ : Real.log s ≤ r.logPoint r.k := by
    rw [Mesh.logPoint,min_self,r.stop,show -2*β*N = -β*N + -β*N by ring,Real.exp_add,
      ← sq,Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.log_le_log hp hs.2
  have aux (k : ℕ) : Real.log s ≤ r.logPoint k → ∃ j ≤ k, Real.log s ∈ r.arc j := by
    induction k with
    | zero =>
      intro h
      exact ⟨0,le_rfl,h₀,h.trans (r.logPoint_mono (Nat.zero_le _))⟩
    | succ k ih =>
      intro h
      rcases le_total (Real.log s) (r.logPoint k) with hh|hh
      · obtain ⟨j,hj,hj'⟩ := ih hh
        exact ⟨j,hj.trans (Nat.le_succ _),hj'⟩
      exact ⟨k,Nat.le_succ _,hh,h⟩
  exact ⟨hp,aux r.k h₁⟩

/-- All radii are covered. At a scheduled insertion the incoming and
outgoing potentials are evaluated separately at the same physical radius. -/
def PhysicalCap (B A₁ : ℝ) (i : Cutoff) (c : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) : Prop :=
  ∃ hn : 0 < (⌊i.length⌋₊:ℝ),
    Nonempty (Mesh q.setup i.length (micro (2+1) B i)) ∧
    ∀ r : Mesh q.setup i.length (micro (2+1) B i),
      let a := Alarm.physical W φ m (2+1) B i.length i c
        (i.y*Real.sqrt G.det/i.length - 1) hG hn r
      let g := coupling i.strength i.ε
      (∀ s ∈ Set.Icc (Real.sqrt (micro (2+1) B i)) (Real.exp (-β*i.length)),
        (∃ j ≤ r.k, Real.log s ∈ r.arc j) ∧
        ∀ j ≤ r.k, Real.log s ∈ r.arc j → |physicalHeight a P j s| < A₁*g^2/100) ∧
      (∀ j < r.k, let s := Real.sqrt (r.t (j+1))
        |physicalHeight a P j s| < A₁*g^2/100 ∧ |physicalHeight a P (j+1) s| < A₁*g^2/100)

theorem physical_cap {A : ℝ} (hB : 0 < B) (i : Cutoff) (c : ℝ) (G : KineticMatrix)
    (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hsize : Record.Corridor i.length i) (hm : |c| ≤ 2*Real.exp (2*i.length))
    (hi : 8*((2+1)+B+1)+2 ≤ i.length)
    (hc : m.StrictCap W φ q B A
      (⟨i,c,G,hs,fun i j _ => hG i j,hsize,hm⟩ : Record.Point i.length 2)) :
    m.PhysicalCap W φ q B (100*A) i c hG := by
  have hn := mesh q.setup (by norm_num : (0:ℝ) ≤ 2+1) hB hi le_rfl
    (by linarith only [i.length_pos] : i.length ≤ 2*i.length)
  obtain ⟨h,hh⟩ := hc hn.some
  refine ⟨h.good.2.1.1,hn,?_⟩
  intro r a g
  obtain ⟨h',hw⟩ := hc r
  have he : 100*A*g^2/100 = A*g^2 := by ring
  have bound (j : ℕ) (hj : j ≤ r.k) (s : ℝ) (hs : 0 < s)
      (ht : Real.log s ∈ r.arc j) : |physicalHeight a P j s| < 100*A*g^2/100 := by
    rw [physicalHeight_log a P j hs,he]
    exact hw j (Nat.lt_succ_of_le hj) _ ht
  constructor
  · intro s hs
    obtain ⟨hp,ht⟩ := radius_segment q r hs
    exact ⟨ht,fun j hj => bound j hj s hp⟩
  intro j hj s
  have hp : 0 < s := Real.sqrt_pos.mpr (r.pos _)
  have ht : Real.log s = r.logPoint (j+1) := by
    rw [Mesh.logPoint,min_eq_left hj]
  exact ⟨bound j hj.le s hp (ht.symm ▸ r.arc_right j),
    bound (j+1) hj s hp (ht.symm ▸ r.arc_left _)⟩

end Critical.Shield.Method

