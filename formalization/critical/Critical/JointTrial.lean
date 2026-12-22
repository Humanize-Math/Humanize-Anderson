import Critical.JointGate

/-! The two-sided estimate of the compressed variational reading
uses the corresponding Dirichlet optimizer at each endpoint. The
perturbation matrix is evaluated on one vector at a time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000

private theorem compare {a : RealAxis.HeatSymbol} {A A' : Hamiltonian}
    {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ)
    (hg' : Screen.Lower a (Screen.form A') t δ)
    {S : Set UnitTorus} {p : UnitTorusL2} {V : Operator} (he : A' = Local.shift A V)
    {T : ℝ} (hb : ∀ u, Local.Optimizer a A t S p u ∨ Local.Optimizer a A' t S p u →
      |Local.quad V u| ≤ T) :
    |Local.reading a A' t S p - Local.reading a A t S p| ≤ T/t := by
  have he' : Local.shift A' (-V) = A := by
    rw [he,← Local.shift_add,add_neg_cancel,Local.shift_zero]
  obtain ⟨u,hu,_⟩ := Local.optimizer S p ht hd hg
  obtain ⟨u',hu',_⟩ := Local.optimizer S p ht hd hg'
  have h₁ := hu.compare V (by rw [← he]; exact hu'.bounded)
  have h₂ := hu'.compare (-V) (by rw [he']; exact hu.bounded)
  rw [← he] at h₁
  rw [he',show Local.quad (-V) u' = -Local.quad V u' by
    simp only [Local.quad,ContinuousLinearMap.neg_apply,inner_neg_left,Complex.neg_re]] at h₂
  rw [Local.reading,Local.reading,← sub_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₂,(abs_le.mp (hb u' (Or.inr hu'))).1],
    by linarith only [h₁,(abs_le.mp (hb u (Or.inl hu))).2]⟩

variable {β N n L B τ : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i)) (hn : 0 < n)
  (F G : ℕ → C(UnitTorus,ℝ))

def layerDelta (l : ℕ) :=
  Screen.correction s.M (r.t (l+1)) (smoothAt r hn l) (Screen.multiplication (F l)) -
  Screen.correction s.M (r.t (l+1)) (smoothAt r hn l) (Screen.multiplication (G l))

def accumulated (b : ℝ) (k : ℕ) :=
  (b:ℂ) • (1:Operator) + ∑ l ∈ Finset.range k, layerDelta i r hn F G l

def thin (D E : ℝ) (k : ℕ) (u : UnitTorusL2) : Prop :=
  ∀ l < k, D*r.t (l+1) < r.t (k+1) →
    charge F G l (smoothAt r hn l u) ≤ E*(r.t (k+1)/(10*s.δ))^2

theorem accumulated_bound {k : ℕ} (hk : k < r.k)
    {x y : UnitTorus} (hy : dist x y ≤ Real.sqrt (r.t (k+1))) (hx : x ∈ activeUnion F G k)
    {D Y M E : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ a, m.edge r n D F G (k,x) a → rowSize r F G a ≤ Y)
    (h₂ : ∀ a, rowSize r F G a ≤ M)
    (b : ℝ) (u : UnitTorusL2) (hu : ‖u‖ ≤ r.t (k+1)/(10*s.δ))
    (hs : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ testing (m.C*n*Real.sqrt (r.t (k+1))) y → u z = 0)
    (hf : thin i r hn F G D E k u) :
    |Local.quad (accumulated i r hn F G b k) u| ≤
      (|b| + k*s.M*(Y+E*M))*(r.t (k+1)/(10*s.δ))^2 := by
  let T := r.t (k+1)/(10*s.δ)
  let V := (b:ℂ) • (1:Operator)
  let Δ := layerDelta i r hn F G
  have hδ (l : ℕ) (hl : l ∈ Finset.range k) :
      |Local.quad (Δ l) u| ≤ s.M*(Y+E*M)*T^2 :=
    gate_row F G l m i r hn hk (Finset.mem_range.mp hl) hy hx hY hM hE h₁ h₂ u hu hs
      (hf l (Finset.mem_range.mp hl))
  have hb : |Local.quad V u| ≤ |b| * T^2 := by
    have hv : ‖V‖ ≤ |b| := by
      refine (norm_smul_le (b:ℂ) (1:Operator)).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    exact (Local.quad_bound V u).trans (mul_le_mul hv
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (abs_nonneg _))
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

theorem trial_bound {k : ℕ} (hk : k < r.k)
    {x y : UnitTorus} (hy : dist x y ≤ Real.sqrt (r.t (k+1))) (hx : x ∈ activeUnion F G k)
    {D Y M E : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ a, m.edge r n D F G (k,x) a → rowSize r F G a ≤ Y)
    (h₂ : ∀ a, rowSize r F G a ≤ M)
    {b : ℝ} {a : RealAxis.HeatSymbol} {A A' : Hamiltonian}
    (hg : Screen.Lower a (Screen.form A) (r.t (k+1)) (10*s.δ))
    (hg' : Screen.Lower a (Screen.form A') (r.t (k+1)) (10*s.δ))
    (he : A' = Local.shift A (accumulated i r hn F G b k))
    {p : UnitTorusL2} (hp : ‖p‖ ≤ 1) :
    let t := r.t (k+1)
    let T := testing (m.C*n*Real.sqrt t) y
    (∀ u, Local.Optimizer a A t T p u ∨ Local.Optimizer a A' t T p u → thin i r hn F G D E k u) →
    |Local.reading a A' t T p - Local.reading a A t T p| ≤
      (|b| + k*s.M*(Y+E*M))*(t/(10*s.δ))^2/t := by
  intro t T hf
  have ht := r.pos (k+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) s.pos
  apply compare ht hd hg hg' he
  intro u hu
  apply accumulated_bound m i r hn F G hk hy hx hY hM hE h₁ h₂ b u _ _ (hf u hu)
  · refine le_trans ?_ (mul_le_of_le_one_right (div_pos ht hd).le hp)
    exact hu.elim (fun h => h.norm_le ht hd hg) (fun h => h.norm_le ht hd hg')
  exact hu.elim Local.Optimizer.supported Local.Optimizer.supported

end Critical.Shield.Method


