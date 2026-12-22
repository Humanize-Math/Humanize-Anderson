import Critical.StripRecord
import Critical.StripBalance
import Critical.PathGuardRange

/-! Recover the twelve physical coordinates from a stored box. The
readout coordinate is not used in the inverse map. -/
noncomputable section
namespace Critical.Trajectory.Body
open Set FixedMass Modes Lifts
set_option maxHeartbeats 320000

variable {N β J δ : ℝ} {x y : Body} {j : ℕ}

theorem locate (k : Fin 10) : ∃ i j : Fin 4, index i j = k := by
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  let p := e.symm k
  refine ⟨p.1.1,p.1.2,?_⟩
  have he : (⟨(min p.1.1 p.1.2,max p.1.1 p.1.2),min_le_max⟩ : Record.Upper) = p :=
    Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2))
  exact (congrArg e he).trans (e.apply_symm_apply k)

theorem norm_kinetic (hδ : 0 ≤ δ) (hg : matrixCube (G x) δ) : ‖kinetic x‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  intro k
  obtain ⟨i,j,rfl⟩ := locate k
  have hh := hg i j
  rw [G,Matrix.of_apply,add_sub_cancel_left] at hh
  exact hh

theorem state_eq (hc : x.1 = y.1) (hg : x.2.1 = y.2.1) (hG : G x = G y) :
    x = y := by
  refine Prod.ext hc (Prod.ext hg (funext fun k => ?_))
  obtain ⟨i,j,rfl⟩ := locate k
  exact add_left_cancel (show (1:KineticMatrix) i j + x.2.2 (index i j) =
    (1:KineticMatrix) i j + y.2.2 (index i j) from congrArg (fun M => M i j) hG)

def state (j : ℕ) (z : Record.Box) : Body :=
  ((z.point j 2 (by norm_num)).c,(z.point j 2 (by norm_num)).g,z.coordinates)

theorem state_cont (j : ℕ) : Continuous (state j) :=
  (Record.Box.continuous_c j 2 (by norm_num)).prodMk
    ((Record.Box.continuous_g j 2 (by norm_num)).prodMk Record.Box.coordinates_cont)

theorem state_matrix (j : ℕ) (z : Record.Box) : G (state j z) = z.matrix := by
  ext i l
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  let k : Record.Upper := ⟨(min i l,max i l),min_le_max⟩
  change (1:KineticMatrix) i l + (z.2.2.2 (e.symm (e k)) : ℝ) =
    (1:KineticMatrix) i l + (z.2.2.2 k : ℝ)
  rw [e.symm_apply_apply]

private theorem strength (j : ℕ) (z : Record.Box) :
    (state j z).2.1 * Real.sqrt (scale j) = (z.cutoff j).strength := by
  change (z.cutoff j).strength/Real.sqrt (z.cutoff j).length * _ = _
  rw [z.length, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (scale_pos j)).ne']

theorem state_inside (j : ℕ) (z : Record.Box) : Inside (scale j) (state j z) :=
  ⟨by rw [strength]; exact z.2.2.1.property,
    (z.point j 2 (by norm_num)).mass,
    norm_kinetic (by norm_num) ((state_matrix _ _).symm ▸ z.cube)⟩

private theorem eq_cut {a b : Cutoff} (h : a.ε = b.ε) (hg : a.strength = b.strength) :
    a = b := by
  cases a
  cases b
  cases h
  cases hg
  rfl

private theorem eq_point {a b : Record.Point N 2} (hi : a.i = b.i)
    (hc : a.c = b.c) (hG : a.G = b.G) : a = b := by
  cases a
  cases b
  cases hi
  cases hc
  cases hG
  rfl

theorem state_record (j : ℕ) (z : Record.Box) :
    record (scale_pos j) (state j z) = z.point j 2 (by norm_num) := by
  rw [exact_record _ _ (state_inside j z)]
  exact eq_point (eq_cut rfl (strength j z)) rfl (state_matrix j z)

theorem state_inverse (z : Record.Box) (h : Inside (scale j) x)
    (he : z.point j 2 (by norm_num) = record (scale_pos j) x) : state j z = x := by
  obtain ⟨hc,hg,hG⟩ := values (scale_pos j) x h
  apply state_eq
  · exact (congrArg Record.Point.c he).trans hc
  · exact (congrArg Record.Point.g he).trans hg
  · exact (state_matrix _ _).trans ((congrArg Record.Point.G he).trans hG)

theorem state_window (z : Record.Box)
    (h : |(z.cutoff j).y*Real.sqrt z.matrix.det/(z.cutoff j).length-1| ≤ 2*β/1000)
    (hk : matrixCube z.matrix (1/Real.sqrt (z.cutoff j).length)) :
    |clock (state j z)/scale j - 1| ≤ 2*β/1000 ∧
      ‖kinetic (state j z)‖ ≤ 1/Real.sqrt (scale j) := by
  have hy := clock_eq (scale_pos j) _ (state_inside j z)
  rw [state_record] at hy
  rw [z.length] at h hk
  rw [clock,state_matrix,← hy]
  exact ⟨h,norm_kinetic (by positivity) (by rwa [state_matrix])⟩

end Critical.Trajectory.Body

