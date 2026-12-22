import Critical.CapFacesContinuity

/-! Locating the old observation on the next schedule. The face is
chosen once for the full family of masses, including ties. -/
noncomputable section
namespace Critical.Cap.Faces
open Set

variable (p : Faces) {y : ℝ}

theorem cover (h : p.r 0 ≤ y) {n : ℕ} (ht : y ≤ p.r n) :
    ∃ i ≤ n, y ∈ p.arc i := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,h,ht.trans (p.ordered (Nat.zero_le _))⟩
  | succ n ih =>
    rcases le_total (p.r n) y with hy|hy
    · exact ⟨n,Nat.le_succ n,hy,ht⟩
    obtain ⟨i,hi,hx⟩ := ih hy
    exact ⟨i,Nat.le_succ_of_le hi,hx⟩

theorem order_of_lt {x : ℝ} {i j : ℕ} (hy : y ∈ p.arc i) (hx : x ∈ p.arc j)
    (hlt : y < x) : i ≤ j := by
  exact le_of_not_gt (fun hl => not_le.mpr hlt (hx.2.trans ((p.ordered hl).trans hy.1)))

theorem last_value {x : ℝ} (hx : x ∈ p.arc p.k) : x = p.r p.k := by
  rw [arc,p.terminal,Icc_self,mem_singleton_iff] at hx
  exact hx

end Critical.Cap.Faces
