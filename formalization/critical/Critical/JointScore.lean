import Critical.JointTrial

/-! Passing from each Dirichlet probe to the actual masked decision.
On the good event the fallback test is either off or multiplied by
zero. The two masks use exactly the same auxiliary field. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Z : Type} [MeasurableSpace Z]

private theorem cross_masks (f g : Choice Z) (d : Density) {w : ℝ} (hw : 0 < w)
    (η : Z → C(UnitTorus,ℝ)) (z : Z) (x : UnitTorus) {E L : ℝ}
    (hs : Switch L) (hl : 0 ≤ L)
    (h : ∀ y, dist x y ≤ w → |f.F z y - g.F z y| ≤ E) :
    |f.mask d hw η z x - g.mask d hw η z x| ≤ 2*L*E := by
  let b : Choice Bool := {
    F := fun i y => if i then f.F z y else g.F z y
    measurable := by
      have hm (c : Choice Z) : Measurable (c.F z) :=
        c.measurable.comp measurable_prodMk_left
      exact Measurable.ite (measurable_fst (measurableSet_singleton true))
        ((hm f).comp measurable_snd) ((hm g).comp measurable_snd)
    range := by
      intro i y
      split
      · exact f.range z y
      exact g.range z y }
  exact b.mask_diff d hw (fun _ => η z) (u := true) (v := false) hs hl rfl h

namespace Method
variable {β N n L B τ : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i)) (hn : 0 < n)
  (a : RealAxis.HeatSymbol) (F G : ℕ → C(UnitTorus,ℝ))

def clean (k : ℕ) (Q : Sample Z) (z : Z) : Prop :=
  let t := r.t (k+1)
  let w := Real.sqrt t
  ∀ y, 6*(10*s.δ) ≤ Screen.rayleigh (sensorRef s a) (Screen.form (Q.A z)) t (testing (m.width.B*w) y) ∨
    2*m.H ≤ (m.probes w).run Q (sensorRef s a) t (m.C*n*w) z y

def sparseProbes (D E : ℝ) (k : ℕ) (A : Hamiltonian) : Prop :=
  let t := r.t (k+1)
  let w := Real.sqrt t
  ∀ y j u, Local.Optimizer a A t (testing (m.C*n*w) y) ((m.probes w).p j y) u →
    thin i r hn F G D E k u

theorem test_first (k : ℕ) (Q : Sample Z) (z : Z) (hg : Screen.Lower a (Screen.form (Q.A z)) (r.t (k+1)) (10*s.δ))
    (hc : m.clean i r (n := n) a k Q z)
    (y : UnitTorus) :
    let t := r.t (k+1)
    let w := Real.sqrt t
    (m.test r a n k Q).F z y = first m.H ((m.probes w).run Q (sensorRef s a) t (m.C*n*w) z y) := by
  intro t w
  rw [m.test_on_gap r a n k Q z hg,rawTest,Probes.choice]
  dsimp only
  unfold decision
  rcases hc y with h|h
  · rw [second_off (mul_pos (by norm_num) s.pos) h,mul_zero,add_zero]
  rw [first_on m.pos h,sub_self,zero_mul,add_zero]

def markCost (U : ℝ) := 2*U*(U/m.H)/(10*s.δ)^2

theorem score_row {k : ℕ} (hk : k < r.k) {x : UnitTorus} (hx : x ∈ activeUnion F G k)
    {D Y M E U : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ u, m.edge r n D F G (k,x) u → rowSize r F G u ≤ Y)
    (h₂ : ∀ u, rowSize r F G u ≤ M) (hs : Switch U) (hu : 0 ≤ U)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
    {b : ℝ} (Q Q' : Sample Z) (z : Z) (η : Z → C(UnitTorus,ℝ))
    (hg : Screen.Lower a (Screen.form (Q.A z)) (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form (Q'.A z)) (r.t (k+1)) (10*s.δ))
    (he : Q'.A z = Local.shift (Q.A z) (accumulated i r hn F G b k))
    (hc : m.clean i r (n := n) a k Q z) (hc' : m.clean i r (n := n) a k Q' z)
    (hf : m.sparseProbes i r hn (sensorRef s a) F G D E k (Q.A z))
    (hf' : m.sparseProbes i r hn (sensorRef s a) F G D E k (Q'.A z))
    (hg₀ : G k = (m.test r a n k Q).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z)
    (hf₀ : F k = (m.test r a n k Q').mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z) :
    rowSize r F G (k,x) ≤ m.markCost U * (|b| + k*s.M*(Y+E*M)) := by
  let t := r.t (k+1)
  let w := Real.sqrt t
  let H := (|b| + k*s.M*(Y+E*M))*(t/(10*s.δ))^2/t
  have ht := r.pos (k+1)
  have hw := Real.sqrt_pos.mpr ht
  have hH := m.pos
  have hδ := s.pos
  have h (y : UnitTorus) (hy : dist x y ≤ w) :
      |(m.test r a n k Q').F z y - (m.test r a n k Q).F z y| ≤ U/m.H*H := by
    rw [m.test_first i r a k Q' z hg' hc',m.test_first i r a k Q z hg hc]
    let p := m.probes w
    have hp : Frozen.Above a (sensorRef s a) := Allowed.above (Or.inr rfl)
    have hb : |p.run Q' (sensorRef s a) t (m.C*n*w) z y - p.run Q (sensorRef s a) t (m.C*n*w) z y| ≤ H := by
      apply score_stable
      intro j
      apply trial_bound m i r hn F G hk hy hx hY hM hE h₁ h₂ (hp.lower ht hg) (hp.lower ht hg') he
        (norms _ hw (Real.sqrt_le_one.mpr (r.unit _ hk)) j y)
      exact fun u h => h.elim (hf y j u) (hf' y j u)
    refine (hs _ _).trans ?_
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hH,div_mul_eq_mul_div,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hH.le) hu
  change (if k < r.k then |F k x-G k x|/t else 0) ≤ _
  rw [if_pos hk,hg₀,hf₀]
  refine (div_le_div_of_nonneg_right
    (cross_masks _ _ m.d hw η z x hs hu h) ht.le).trans_eq ?_
  unfold H markCost t
  field_simp
  ring

end Method
end Critical.Shield

