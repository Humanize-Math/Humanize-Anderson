import Critical.JointMask
import Critical.LocalUpperPhysical
import Critical.LocalRefreshSample

/-! Propagation of the mass difference through the finite physical tape.
The comparison uses identical auxiliary fields and therefore depends
only on the change in the input operator at each step. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000

variable {β N τ n : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem base_variation (c v : ℝ) (z : Tape j) :
    ‖(base i B c d j).V z - (base i B v d j).V z‖ ≤ |c-v| := by
  let f (x : ℝ) := clampedPotential B i.strength i.ε (z 0) -
    ContinuousMap.const UnitTorus ((x-1:ℝ):ℂ)
  change ‖-torusMultiplicationCLM (L := 1) (f c) - -torusMultiplicationCLM (L := 1) (f v)‖ ≤ _
  rw [neg_sub_neg,← map_sub,torusMultiplicationCLM_apply]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
  intro y
  dsimp only [f]
  rw [sub_sub_sub_cancel_left,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    ContinuousMap.const_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sub_sub_sub_cancel_right]

private def gate (c : ℝ) (k : ℕ) (z : Tape j) :=
  (m.replay r a j n).m k (m.startAt i r B c d a hn j k) z

private def spread (k : ℕ) := Screen.CutHeat.operator
  (div_pos (r.pos (k+1)) (sq_pos_of_pos hn)) (Seed.χ_measurable (r.t (k+1)))
    (Seed.χ_range (r.t (k+1)))

private theorem next_V (c : ℝ) (k : ℕ) (z : Tape j) :
    (m.startAt i r B c d a hn j (k+1)).V z =
      (m.startAt i r B c d a hn j k).V z +
        Screen.correction s.M (r.t (k+1)) (spread r hn k)
          (Screen.multiplication (m.gate i r B d a hn j c k z)) := by
  let l := m.staged i r B c d a hn j k
  have he : l.K (fun _ => true) z = Screen.multiplication (m.gate i r B d a hn j c k z) :=
    (m.replay r a j n).change r hn (base i B c d j) k z
  exact congrArg (fun K => (m.startAt i r B c d a hn j k).V z +
    Screen.correction s.M (r.t (k+1)) (spread r hn k) K) he

private def stepCost (k : ℕ) (L : ℝ) :=
  let Φ := spread r hn k
  1 + (|s.M/r.t (k+1)| * ‖Φ.adjoint‖ * ‖Φ‖)*(m.gain L*r.t (k+1))

private theorem step_nonneg (k : ℕ) {L : ℝ} (hl : 0 ≤ L) :
    0 ≤ m.stepCost r hn k L := by
  have hg := m.gain_nonneg hl
  have ht := r.pos (k+1)
  unfold stepCost
  dsimp only
  positivity

private theorem step_variation {L : ℝ} (hl : 0 ≤ L) (hs : Switch L) (k : ℕ)
    (c v : ℝ) (z : Tape j)
    (hg : Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A z))
      (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form ((m.startAt i r B v d a hn j k).A z))
      (r.t (k+1)) (10*s.δ))
    (hp : ∀ l y, ‖(m.probes (Real.sqrt (r.t (k+1)))).p l y‖ ≤ 1) :
    ‖(m.startAt i r B c d a hn j (k+1)).V z -
      (m.startAt i r B v d a hn j (k+1)).V z‖ ≤ m.stepCost r hn k L *
      ‖(m.startAt i r B c d a hn j k).V z - (m.startAt i r B v d a hn j k).V z‖ := by
  let b := m.startAt i r B c d a hn j k
  let b' := m.startAt i r B v d a hn j k
  have hb : b.ref = b'.ref := (m.base_ref i r B c d a hn j k).trans
    (m.base_ref i r B v d a hn j k).symm
  have hh := m.mask_variation r a hl hs n k b b' hb z (jitter r j n k) hg hg' hp
  have hm := multiplication_variation (m.gate i r B d a hn j c k z)
    (m.gate i r B d a hn j v k z)
    (mul_nonneg (mul_nonneg (m.gain_nonneg hl) (r.pos (k+1)).le)
      (norm_nonneg (b.V z-b'.V z))) hh
  rw [m.next_V i r B d a hn j c,m.next_V i r B d a hn j v,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  refine (add_le_add (le_refl _) ((correction_variation _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hm (by positivity)))).trans_eq ?_
  unfold stepCost
  dsimp only [b,b']
  ring

variable {B} {U : ℝ} (t : Mesh s N (micro U B i)) {G : KineticMatrix}
  (hG : matrixCube G (1/8))

theorem start_variation (hu : 0 ≤ U) (hB : 0 < B)
    (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good N n)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ l y, ‖(m.probes w).p l y‖ ≤ 1)
    (k : ℕ) (hk : k ≤ t.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c v : ℝ, |c-1| ≤ U/i.ε^2 → |v-1| ≤ U/i.ε^2 → ∀ z : Tape j,
      ‖(m.startAt i t B c d (matrixHeat G hG) hn j k).V z -
        (m.startAt i t B v d (matrixHeat G hG) hn j k).V z‖ ≤ C * |c-v| := by
  obtain ⟨L,hL,hS⟩ := switch_exists
  induction k with
  | zero =>
    refine ⟨1,zero_le_one,fun c v _ _ z => ?_⟩
    rw [one_mul]
    exact base_variation i B d j c v z
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih (Nat.le_of_succ_le hk)
    let w := Real.sqrt (t.t (k+1))
    have hw : w ≤ 1 := Real.sqrt_le_one.mpr (t.unit (k+1) hk)
    have h₀ := m.step_nonneg t hn k hL.le
    refine ⟨_,mul_nonneg h₀ hC,?_⟩
    intro c v hc₁ hv₁ z
    have hg₁ := m.replay_gap i t B c d hn j hG fit hg hp good z
      (base_clipped i B c d j hu hB hc₁ z) k hk
    have hg₂ := m.replay_gap i t B v d hn j hG fit hg hp good z
      (base_clipped i B v d j hu hB hv₁ z) k hk
    rw [mul_assoc]
    exact (m.step_variation i t B d (matrixHeat G hG) hn j hL.le hS k c v z hg₁ hg₂
      (norms w (Real.sqrt_pos.mpr (t.pos _)) hw)).trans
        (mul_le_mul_of_nonneg_left (hc c v hc₁ hv₁ z) h₀)

end Critical.Shield.Method
