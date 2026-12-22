import Critical.JointRates

/-! The exponential cost on exceptional samples must be set before
choosing kernel budgets, spatial window sizes and the number of probes.
Count all complete geometric steps from the actual microscopic time. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

namespace Seed.Mesh
variable {β N L B : ℝ} {i : Cutoff} {s : Setup β}

theorem full_steps (r : Mesh s N (micro L B i)) (hl : 0 ≤ L) (hb : 0 < B)
    (hi : i.length ≤ 2*N) (ht : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20)
    (k : ℕ) (hk : k < r.k) :
    (k:ℝ) ≤ 6/Real.log (1+s.g)*N := by
  have hg := s.ratio
  have hp : 0 < 1+s.g := by positivity
  have hh : 0 < Real.log (1+s.g) := Real.log_pos (by linarith only [hg])
  have he : Real.log (r.t k) = Real.log (r.t 0) + (k:ℝ)*Real.log (1+s.g) := by
    clear hh
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← r.full k hk,Real.log_mul hp.ne' (r.pos k).ne',
        ih (Nat.lt_of_succ_lt hk), Nat.cast_succ]
      ring
  have hu := Real.log_nonpos (r.pos k).le (r.unit k hk.le)
  have hn : 0 ≤ N := by linarith only [i.length_pos,hi]
  have hstart : Real.log (r.t 0) =
      -2*((⌊i.length⌋₊:ℝ)+1) - Real.log (8*(L+B+1)) := by
    rw [r.start,micro,Real.log_div (Real.exp_pos _).ne'
      (by positivity : 8*(L+B+1) ≠ 0),Real.log_exp]
  rw [hstart] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith only [he,hu,ht,hi,Nat.floor_le i.length_pos.le,
    mul_le_of_le_one_left hn s.short,hn]

end Seed.Mesh

namespace Shield.Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B c v : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i))
  (d : Kinetic) (hn : 0 < n) {G : KineticMatrix} (hG : matrixCube G (1/8))

def uniformRate (U : ℝ) :=
  m.gain U + (s.M*m.gain U)*(6/Real.log (1+s.g))

theorem decision_uniform (hl : 0 ≤ L) (hb : 0 < B) (fit : Fits s N n m.width.B)
    (hg : d.D = (matrixKinetic G hG).D) (hp : Principal d) (good : s.Good N n)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    {U : ℝ} (hu : 0 ≤ U) (hs : Switch U)
    (hi : i.length ≤ 2*N) (ht₀ : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20)
    (hN : 1 ≤ N) (k : ℕ) (hk : k < r.k) (z : Space Ω) (x : UnitTorus) :
    let a := matrixHeat G hG
    |m.decisionAt W φ i r B d a hn v k z x - m.decisionAt W φ i r B d a hn c k z x| ≤
      r.t (k+1) * Real.exp (m.uniformRate U*N) * |v-c| := by
  have hu' := m.gain_nonneg hu
  have ht := r.pos (k+1)
  have hM := s.nonneg
  refine (m.decision_step W φ i r d hn hG hl hb fit hg hp good norms hc hv hu hs k hk z x).trans
    ((mul_le_mul_of_nonneg_left
      (m.initial_to_layer W φ i r d hn hG hl hb fit hg hp good norms hc hv hu hs k hk.le z)
      (by positivity : 0 ≤ m.gain U * r.t (k+1))).trans ?_)
  rw [← mul_assoc,mul_comm (m.gain U),mul_assoc (r.t (k+1))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ ht.le
  have h₁ : m.gain U ≤ Real.exp (m.gain U) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₂ : 1+s.M*m.gain U ≤ Real.exp (s.M*m.gain U) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ k) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,uniformRate]
  have hh := r.full_steps hl hb hi ht₀ k hk
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hM hu'), mul_le_mul_of_nonneg_left hN hu']

end Shield.Method
end Critical
