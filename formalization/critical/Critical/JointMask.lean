import Critical.ScoreNoiseChoice
import Critical.LocalMaskSimulation

/-! Uniform variation of a mask at fixed scale and fixed jitter. Put
the two operators on the two-point measurable space to apply the
same-sample variational comparison. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

private def binary (b d : Sample Z) (z : Z) : Sample Bool where
  ref := b.ref
  V i := if i then b.V z else d.V z
  meas _ := measurable_of_countable _
  symm i u v := by
    split
    · exact b.symm _ _ _
    · exact d.symm _ _ _

private theorem same_decision {Z' : Type} [MeasurableSpace Z'] {b : Sample Z} {d : Sample Z'}
    {u : Z} {v : Z'} (h : b.A u = d.A v) (k : ℕ) (n : ℝ) :
    (m.test r a n k b).F u = (m.test r a n k d).F v := by
  funext y
  simp only [test,Frozen.guarded,Probes.run,h]

private theorem same_action {Z' : Type} [MeasurableSpace Z'] {b : Sample Z} {d : Sample Z'}
    (η : Z → C(UnitTorus,ℝ)) (η' : Z' → C(UnitTorus,ℝ)) {u : Z} {v : Z'}
    (h : b.A u = d.A v) (he : η u = η' v) (k : ℕ) (n : ℝ) (x : UnitTorus) :
    (m.test r a n k b).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η u x =
      (m.test r a n k d).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η' v x := by
  change ψ ((m.test r a n k b).smooth m.d _ u x + j₀ (η u x)) =
    ψ ((m.test r a n k d).smooth m.d _ v x + j₀ (η' v x))
  simp only [he,Choice.smooth,m.same_decision r a h k n]

def gain (L : ℝ) := 2*L*responseCost L m.H (10*s.δ) (20*s.δ)

theorem gain_nonneg {L : ℝ} (hl : 0 ≤ L) : 0 ≤ m.gain L :=
  mul_nonneg (mul_nonneg (by norm_num) hl)
    (responseCost_nonneg hl m.pos (mul_pos (by norm_num) s.pos))

theorem mask_variation {L : ℝ} (hl : 0 ≤ L) (hs : Switch L) (n : ℝ) (k : ℕ)
    (b d : Sample Z) (hb : b.ref = d.ref) (z : Z) (η : Z → C(UnitTorus,ℝ))
    (hg : Screen.Lower a (Screen.form (b.A z)) (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form (d.A z)) (r.t (k+1)) (10*s.δ))
    (hp : ∀ i y, ‖(m.probes (Real.sqrt (r.t (k+1)))).p i y‖ ≤ 1) (x : UnitTorus) :
    |(m.test r a n k b).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z x -
      (m.test r a n k d).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z x| ≤
      m.gain L * r.t (k+1) * ‖b.V z - d.V z‖ := by
  let g := binary b d z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have h₁ : b.A z = g.A true := rfl
  have h₂ : d.A z = g.A false := by
    change d.ref.D + (d.V z).toLinearMap.comp UnitTorusDomain.subtype =
      b.ref.D + (d.V z).toLinearMap.comp UnitTorusDomain.subtype
    rw [hb]
  rw [m.same_action r a η ξ h₁ rfl,m.same_action r a η ξ h₂ rfl]
  rw [h₁] at hg
  rw [h₂] at hg'
  rw [← show 20*s.δ/2 = 10*s.δ by ring] at hg hg'
  have hd := mul_pos (show (0:ℝ) < 20 by norm_num) s.pos
  let t := r.t (k+1)
  let w := Real.sqrt t
  let p := m.probes w
  have hh : ∀ y, dist x y ≤ w →
      |(m.test r a n k g).F true y - (m.test r a n k g).F false y| ≤
        responseCost L m.H (10*s.δ) (20*s.δ) * t * ‖b.V z-d.V z‖ := by
    intro y _
    let a' := sensorRef s a
    have hu : Frozen.Above a a' :=
      Frozen.above (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a
    have ht := hu.lower (r.pos _) hg
    have ht' := hu.lower (r.pos _) hg'
    have hh := p.cappedChoice_difference g a' (r.pos (k+1)) hs hl m.pos
      (mul_pos (show (0:ℝ) < 10 by norm_num) s.pos) hd (m.width.B*w) (m.C*n*w)
      true false y (fun i => hp i y)
    rw [p.cappedChoice_eq g a' _ hd _ _ _ _ _ ht,
      p.cappedChoice_eq g a' _ hd _ _ _ _ _ ht'] at hh
    rw [show 20*s.δ/2 = 10*s.δ by ring] at hg hg'
    rw [m.test_on_gap r a n k g true hg,m.test_on_gap r a n k g false hg']
    exact hh
  exact ((m.test r a n k g).mask_diff m.d (Real.sqrt_pos.mpr (r.pos (k+1))) ξ
    (u := true) (v := false) hs hl rfl hh).trans_eq
    (by unfold gain t; ring)

theorem multiplication_variation (u v : C(UnitTorus,ℝ)) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ x, |u x - v x| ≤ E) : ‖Screen.multiplication u - Screen.multiplication v‖ ≤ E := by
  let f (z : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
    ⟨fun x => (z x:ℂ),Complex.continuous_ofReal.comp z.continuous⟩
  change ‖torusMultiplicationCLM (L := 1) (f u) - torusMultiplicationCLM (L := 1) (f v)‖ ≤ E
  rw [← map_sub,torusMultiplicationCLM_apply]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ he).mpr
  intro y
  change ‖(u y:ℂ) - (v y:ℂ)‖ ≤ E
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h _

theorem correction_variation (M t : ℝ) (Φ K K' : Operator) :
    ‖Screen.correction M t Φ K - Screen.correction M t Φ K'‖ ≤
      (|M/t| * ‖Φ.adjoint‖ * ‖Φ‖) * ‖K-K'‖ := by
  rw [Screen.correction,Screen.correction,← smul_sub,← sub_mul,← mul_sub,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (abs_nonneg _)).trans_eq
      (by ring)

end Critical.Shield.Method
