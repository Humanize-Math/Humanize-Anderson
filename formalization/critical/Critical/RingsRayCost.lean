import Critical.RingsTransfer
import Critical.RingsRaySparse

/-! Local Lipschitz comparison for the *two* transitions defining
a mask. The lower Rayleigh branch is kept, including ties. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance ringsRayCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Rings
theorem accumulated_relative {k : ℕ} (hk : k < r.k)
    {x y : UnitTorus} (hy : dist x y ≤ Real.sqrt (r.t (k+1))) (hx : x ∈ activeUnion F G k)
    {D Y M E : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ a, m.edge r n D F G (k,x) a → rowSize r F G a ≤ Y)
    (h₂ : ∀ a, rowSize r F G a ≤ M)
    (b : ℝ) (u : UnitTorusL2) 
    (hs : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ testing (m.C*n*Real.sqrt (r.t (k+1))) y → u z = 0)
    (hf : ∀ l < k, D*r.t (l+1) < r.t (k+1) →
      charge F G l (smoothAt r hn l u) ≤ E*‖u‖^2) :
    |Local.quad (accumulated i r hn F G b k) u| ≤
      (|b| + k*s.M*(Y+E*M))*(‖u‖)^2 := by
  let T := ‖u‖
  let V := (b:ℂ) • (1:Operator)
  let Δ := layerDelta i r hn F G
  have hδ (l : ℕ) (hl : l ∈ Finset.range k) :
      |Local.quad (Δ l) u| ≤ s.M*(Y+E*M)*T^2 :=
    gate_row F G l m i r hn hk (Finset.mem_range.mp hl) hy hx hY hM hE h₁ h₂ u le_rfl hs
      (hf l (Finset.mem_range.mp hl))
  have hb : |Local.quad V u| ≤ |b| * T^2 := by
    have hv : ‖V‖ ≤ |b| := by
      refine (norm_smul_le (b:ℂ) (1:Operator)).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    exact (Local.quad_bound V u).trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have he : Local.quad (accumulated i r hn F G b k) u =
      Local.quad V u + ∑ l ∈ Finset.range k, Local.quad (Δ l) u := by
    simp only [Local.quad,accumulated,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply,inner_add_left,sum_inner,Complex.add_re,Complex.re_sum,V,Δ]
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hb ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hδ))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold T
  ring


theorem ray_relative {k : ℕ} (hk : k < r.k) (hw : m.width.B ≤ m.C*n)
    {x y : UnitTorus} (hy : dist x y ≤ Real.sqrt (r.t (k+1))) (hx : x ∈ activeUnion F G k)
    {D Y M E : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ u, m.edge r n D F G (k,x) u → rowSize r F G u ≤ Y)
    (h₂ : ∀ u, rowSize r F G u ≤ M) {b : ℝ} {A A' : Hamiltonian}
    (hg : Screen.Lower a (Screen.form A) (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form A') (r.t (k+1)) (10*s.δ))
    (he : A' = Local.shift A (accumulated i r hn F G b k))
    (hf : RaySparse i r hn a F G D E k A (m.width.B*Real.sqrt (r.t (k+1))))
    (hf' : RaySparse i r hn a F G D E k A' (m.width.B*Real.sqrt (r.t (k+1)))) :
    let t := r.t (k+1)
    let T := testing (m.width.B*Real.sqrt t) y
    |Rings.base a A' t (10*s.δ) T-Rings.base a A t (10*s.δ) T| ≤
      (|b| + k*s.M*(Y+E*M))*(t/(10*s.δ))^2/t := by
  intro t T
  have ht : 0 < t := r.pos _
  have hm := s.nonneg
  have hδ := mul_pos (by norm_num : (0:ℝ) < 10) s.pos
  have h₀ : t*(|b| + k*s.M*(Y+E*M)) ≤ (|b| + k*s.M*(Y+E*M))*(t/(10*s.δ))^2/t := by
    rw [le_div_iff₀ ht,show t*(|b| + k*s.M*(Y+E*M))*t =
      (|b| + k*s.M*(Y+E*M))*t^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le
      (le_div_self ht.le hδ (by linarith only [s.small])) 2) (by positivity)
  refine le_trans (base_diff ht hg hg' (tolerance_pos r k) (by positivity) ?_) h₀
  intro u ε hε htol hu
  have hu' : Screen.Supported u T := hu.elim Low.supported Low.supported
  have hs : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ testing (m.C*n*Real.sqrt t) y → (u:UnitTorusL2) z = 0 := by
    filter_upwards [hu'] with z hz h'
    exact hz (fun h => h' (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)) h))
  rw [he,Screen.form,Local.shift_apply,inner_add_left,Complex.add_re,Screen.form,
    add_sub_cancel_left]
  exact accumulated_relative m i r hn F G hk hy hx hY hM hE h₁ h₂ b u hs
    (hu.elim (hf y u ε hε htol) (hf' y u ε hε htol))

def mixedCost (U : ℝ) := m.switchCost U/(10*s.δ)^2

theorem mixed_row {k : ℕ} (hk : k < r.k) (hw₀ : m.width.B ≤ m.C*n) {x : UnitTorus} (hx : x ∈ activeUnion F G k)
    {D Y M E U : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ u, m.edge r n D F G (k,x) u → rowSize r F G u ≤ Y)
    (h₂ : ∀ u, rowSize r F G u ≤ M) (hs : Switch U) (hu : 0 ≤ U)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
    {b : ℝ} (Q Q' : Sample Z) (z : Z) (η : Z → C(UnitTorus,ℝ))
    (hg : Screen.Lower a (Screen.form (Q.A z)) (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form (Q'.A z)) (r.t (k+1)) (10*s.δ))
    (he : Q'.A z = Local.shift (Q.A z) (accumulated i r hn F G b k))
    (hc : RaySparse i r hn (sensorRef s a) F G D E k (Q.A z) (m.width.B*Real.sqrt (r.t (k+1))))
    (hc' : RaySparse i r hn (sensorRef s a) F G D E k (Q'.A z) (m.width.B*Real.sqrt (r.t (k+1))))
    (hf : m.sparseProbes i r hn (sensorRef s a) F G D E k (Q.A z))
    (hf' : m.sparseProbes i r hn (sensorRef s a) F G D E k (Q'.A z))
    (hg₀ : G k = (m.test r a n k Q).mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z)
    (hf₀ : F k = (m.test r a n k Q').mask m.d (Real.sqrt_pos.mpr (r.pos (k+1))) η z) :
    rowSize r F G (k,x) ≤ m.mixedCost U * (|b| + k*s.M*(Y+E*M)) := by
  let t := r.t (k+1)
  let w := Real.sqrt t
  let H := (|b| + k*s.M*(Y+E*M))*(t/(10*s.δ))^2/t
  have ht := r.pos (k+1)
  have hw := Real.sqrt_pos.mpr ht
  have hδ := s.pos
  have h (y : UnitTorus) (hy : dist x y ≤ w) :
      |(m.test r a n k Q').F z y - (m.test r a n k Q).F z y| ≤ (U/m.H+U/(10*s.δ))*H := by
    let p := m.probes w
    have hp : Frozen.Above a (sensorRef s a) := Allowed.above (Or.inr rfl)
    have hb : |p.run Q' (sensorRef s a) t (m.C*n*w) z y - p.run Q (sensorRef s a) t (m.C*n*w) z y| ≤ H := by
      apply score_stable
      intro j
      apply trial_bound m i r hn F G hk hy hx hY hM hE h₁ h₂ (hp.lower ht hg) (hp.lower ht hg') he
        (norms _ hw (Real.sqrt_le_one.mpr (r.unit _ hk)) j y)
      exact fun u h => h.elim (hf y j u) (hf' y j u)
    have hd := mul_pos (by norm_num : (0:ℝ) < 10) hδ
    rw [m.test_on_gap r a n k Q' z hg',m.test_on_gap r a n k Q z hg,
      rawTest,rawTest,Probes.choice,Probes.choice]
    dsimp only
    rw [Rings.clipped _ _ _ hd,Rings.clipped _ _ _ hd]
    exact hs.decision_bound hu m.pos hd hb
      (ray_relative m i r hn (sensorRef s a) F G hk hw₀ hy hx hY hM hE h₁ h₂ (hp.lower ht hg) (hp.lower ht hg') he hc hc')
  change (if k < r.k then |F k x-G k x|/t else 0) ≤ _
  rw [if_pos hk,hg₀,hf₀]
  refine (div_le_div_of_nonneg_right
    (cross_masks _ _ m.d hw η z x hs hu h) ht.le).trans_eq ?_
  unfold H mixedCost switchCost t
  field_simp
  ring


end Method
end Critical.Shield
