import Critical.AlarmAlignBody

/-! Interpolation between masses leaves the physical cutoff and
matrix unchanged. The bounds on the mass are convex. -/
noncomputable section
namespace Critical.Trajectory.Body
open Set FixedMass Modes Lifts
set_option maxHeartbeats 280000

variable {β J L : ℝ} {j : ℕ}

def massFibre (j : ℕ) (z : Record.Box) (t : ℝ) : Body :=
  (t,(state j z).2)

theorem massFibre_cont (j : ℕ) (z : Record.Box) : Continuous (massFibre j z) :=
  continuous_id.prodMk continuous_const

theorem massFibre_data (z : Record.Box) (hL : 0 ≤ L) (hl : L = 2)
    (t : ℝ) (ht : |t| ≤ L*Real.exp (2*scale j)) :
    let x := massFibre j z t
    let p := z.point j L hL
    let a := record (scale_pos j) x
    Inside (scale j) x ∧ a.i = p.i ∧ a.c = t ∧ a.G = p.G ∧ a.g = p.g := by
  subst L
  intro x p a
  have hs := state_inside j z
  have hi : Inside (scale j) x := ⟨hs.strength,ht,hs.matrix⟩
  have he : a.i = (record (scale_pos j) (state j z)).i := by
    unfold a
    rw [exact_record _ _ hi,exact_record _ _ hs]
    rfl
  rw [state_record] at he
  exact ⟨hi,he,(values _ _ hi).1,(values _ _ hi).2.2.trans (state_matrix j z),
    (values _ _ hi).2.1⟩

theorem massFibre_safe (z : Record.Box) (hL : 0 ≤ L) (hl : L = 2)
    (t : ℝ) (ht : |t| ≤ L*Real.exp (2*scale j))
    (hβ : 1/Real.sqrt (scale j) ≤ 2*β/1000) :
    let p := z.point j L hL
    matrixCube p.G (1/Real.sqrt (scale j)) →
    |p.i.y*Real.sqrt p.G.det/scale j-1| ≤ 1/Real.sqrt (scale j) →
    |t-1| < J*p.g^2/p.i.ε^2 → Safe β J (scale j) (massFibre j z t) := by
  intro p hG hy hm
  obtain ⟨hi,he,_,hg,hu⟩ := massFibre_data z hL hl t ht
  have ha := values (scale_pos j) _ hi
  rw [← he,← hg,ha.2.2,clock_eq _ _ hi] at hy
  rw [← he,← hu,ha.2.1,record_scale] at hm
  rw [← hg,ha.2.2] at hG
  exact ⟨hi,hm,hy.trans hβ,norm_kinetic (by positivity) hG⟩

theorem massFibre_between {a b d : ℝ} (ha : |a-1| < d) (hb : |b-1| < d)
    {t : ℝ} (ht : t ∈ uIcc a b) : |t-1| < d := by
  have hlo : 1-d < min a b := lt_min (by linarith only [(abs_lt.mp ha).1])
    (by linarith only [(abs_lt.mp hb).1])
  have hhi : max a b < 1+d := max_lt (by linarith only [(abs_lt.mp ha).2])
    (by linarith only [(abs_lt.mp hb).2])
  exact abs_lt.mpr ⟨by linarith only [hlo,ht.1],by linarith only [hhi,ht.2]⟩

end Critical.Trajectory.Body
