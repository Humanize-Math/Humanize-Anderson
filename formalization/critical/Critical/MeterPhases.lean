import Critical.MeterAmplitude
import Critical.RadialUpdate

/-! For a fixed finite grid the corrections depend in a Lipschitz
way on the principal matrix and the initial bounded potential.
Constants are allowed to depend on the grid, but not on the noise. -/
noncomputable section
namespace Critical.Shield.Method

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open VaryMatrix
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 570000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β} (m : Method s) (r : Mesh s N τ) (hn : 0 < n)

private def stageHeat (k : ℕ) := Screen.CutHeat.operator
  (div_pos (r.pos (k+1)) (sq_pos_of_pos hn)) (Seed.χ_measurable (r.t (k+1)))
    (Seed.χ_range (r.t (k+1)))

private theorem increment (f : Rule (Space Ω)) (d : Sample (Space Ω)) (k : ℕ) (z : Space Ω) :
    (VaryMass.phase r hn f d (k+1)).V z = (VaryMass.phase r hn f d k).V z +
      Screen.correction s.M (r.t (k+1)) (stageHeat r hn k)
        (Screen.multiplication (f.m k (VaryMass.phase r hn f d k) z)) := by
  unfold VaryMass.phase
  rw [← f.change r hn d k z]
  rfl

theorem phase_change (j : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Space Ω) {G H : KineticMatrix}
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8)) (d e : Sample (Space Ω)),
    d.ref.D = (matrixKinetic G hG).D → e.ref.D = (matrixKinetic H hH).D →
    (∀ k < j, let f := VaryMass.phase r hn (m.rule W r (matrixHeat G hG) n) d k
              ‖f.V z‖ ≤ M ∧ Screen.Lower (matrixHeat G hG)
                (Screen.form (f.A z)) (r.t (k+1)) (10*s.δ)) →
    (∀ k < j, let f := VaryMass.phase r hn (m.rule W r (matrixHeat H hH) n) e k
              ‖f.V z‖ ≤ M ∧ Screen.Lower (matrixHeat H hH)
                (Screen.form (f.A z)) (r.t (k+1)) (10*s.δ)) →
    ∀ {ε : ℝ}, 0 ≤ ε → (∀ i j, |G i j - H i j| ≤ ε) → ‖d.V z - e.V z‖ ≤ ε →
    ‖(VaryMass.phase r hn (m.rule W r (matrixHeat G hG) n) d j).V z -
      (VaryMass.phase r hn (m.rule W r (matrixHeat H hH) n) e j).V z‖ ≤ C*ε := by
  induction j with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro z G H hG hH d e _ _ _ _ ε _ _ hv
    rw [one_mul]
    exact hv
  | succ j ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := m.mask_change (Z := Space Ω) r n j hM
    let T := stageHeat r hn j
    let A := |s.M/r.t (j+1)| * ‖T.adjoint‖ * ‖T‖
    have hA : 0 ≤ A := by unfold A; positivity
    have hh := zero_le_one.trans hC
    refine ⟨C+A*(D*C),hC.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro z G H hG hH d e hd' he' ld le ε he h hv
    have hv' := hc z hG hH d e hd' he'
      (fun i hi => ld i (Nat.lt_succ_of_lt hi)) (fun i hi => le i (Nat.lt_succ_of_lt hi))
      he h hv
    let f := m.rule W r (matrixHeat G hG) n
    let g := m.rule W r (matrixHeat H hH) n
    have hd₁ : (VaryMass.phase r hn f d j).ref = d.ref := f.principal r hn d j
    have he₁ : (VaryMass.phase r hn g e j).ref = e.ref := g.principal r hn e j
    have hb := hd z (m.input W r n j) hG hH (VaryMass.phase r hn f d j) (VaryMass.phase r hn g e j)
      (by rw [hd₁,hd']) (by rw [he₁,he']) (ld j (Nat.lt_succ_self _))
      (le j (Nat.lt_succ_self _)) (mul_nonneg hh he)
      (fun i k => (h i k).trans (le_mul_of_one_le_left he hC)) hv'
    rw [increment,increment,add_sub_add_comm]
    apply (norm_add_le _ _).trans
    exact (add_le_add hv' ((correction_variation _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left hb hA))).trans_eq
      (by rw [add_mul,mul_assoc A,mul_assoc D])

end Critical.Shield.Method
