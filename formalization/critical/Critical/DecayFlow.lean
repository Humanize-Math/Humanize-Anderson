import Critical.DecayUniform
import Critical.DecayInsertion
import Critical.SeedPaint
import Critical.MaskKineticSeed

/-! The commutator budget along the full prefix, ending with an
arbitrary partial mask, at the half-time isotropic reference. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes Seed
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {n β N τ : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)

theorem initial {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (B : ℝ) (i : Cutoff) (c : ℝ) (D : Kinetic) (x : Ω × ℝ) (w : ℝ) :
    Prepared ((Seed.sample φ W B i c D).V x) w 0 := by
  exact Prepared.locality (fun ψ => Shield.seed_commutes φ W B i c D x
    (unitTorusExponentialWeight ψ))

private theorem short {k t w : ℝ} (hk : 0 ≤ k) (hw : 0 < w)
    (hs : 4*k*w ≤ 1) (hn' : 2 ≤ n) (ht : t ≤ 2*w^2) :
    t/n^2*(4*k)^2 ≤ 1 := by
  have he : 2 ≤ n^2 := by nlinarith only [hn']
  have hd : t/n^2 ≤ w^2 := (div_le_iff₀ (by linarith only [he])).mpr
    (ht.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [mul_comm,← mul_pow]
  exact pow_le_one₀ (by positivity) hs

theorem layer (hn' : 2 ≤ n) {w : ℝ} (hw : 0 < w)
    (j : ℕ) (ht : r.t (j+1) ≤ 2*w^2) (x : Cells.Mask ((p.flow r hn).cells j)) (ω : Z) :
    Prepared (((p.flow r hn).layer d j).U x ω) w (fee s.M n) := by
  intro ψ k g hs
  exact insertion g s.nonneg (r.pos (j+1)) (div_pos (r.pos _) (sq_pos_of_pos hn))
    rfl (short g.nonneg hw hs hn' ht) (χ_measurable _) (χ_range _)
    (cells ((p.masks r).cell j) x ω)

theorem partial_cost (hn' : 2 ≤ n) (j : ℕ) (hj : j < r.k)
    (x : Cells.Mask ((p.flow r hn).cells j)) (ω : Z)
    {w : ℝ} (hw : 0 < w) (ht : r.t (j+1) = 2*w^2)
    (h₀ : Prepared (d.V ω) w 0) :
    Prepared ((((p.flow r hn).layer d j).sample x).V ω) w
      (((j+1:ℕ):ℝ)*fee s.M n) := by
  have hi (i : ℕ) (hi : i ≤ j) :
      Prepared (((p.flow r hn).before d i).V ω) w ((i:ℝ)*fee s.M n) := by
    induction i with
    | zero =>
      rw [Flow.before,Nat.cast_zero,zero_mul]
      exact h₀
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact Prepared.add (ih (Nat.le_of_succ_le hi)) (layer p r hn d hn' hw i
        ((r.increasing (Nat.succ_le_succ (Nat.le_of_succ_le hi)) hj).trans_eq ht)
        (fun _ => true) ω)
  rw [Nat.cast_succ,add_mul,one_mul]
  intro ψ k g h₁
  exact Prepared.add (hi j le_rfl) (layer p r hn d hn' hw j ht.le x ω) g h₁

theorem prepared (hn' : 2 ≤ n) (j : ℕ) (hj : j < r.k)
    (x : Cells.Mask ((p.flow r hn).cells j)) (ω : Z)
    (h₀ : Prepared (d.V ω) (Real.sqrt (r.t (j+1)/2)) 0)
    {B : ℝ} (hb : ((j+1:ℕ):ℝ)*fee s.M n ≤ B) :
    Prepared ((((p.flow r hn).layer d j).sample x).V ω) (Real.sqrt (r.t (j+1)/2)) B := by
  have hp := half_pos (r.pos (j+1))
  intro ψ k g h₁
  exact Prepared.mono (partial_cost p r hn d hn' j hj x ω (Real.sqrt_pos.mpr hp)
    (by rw [Real.sq_sqrt hp.le]; ring) h₀) hb g h₁

end Critical.Decay

