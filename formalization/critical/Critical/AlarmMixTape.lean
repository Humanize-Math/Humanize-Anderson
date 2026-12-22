import Critical.AlarmMix
import Critical.AlarmL2
import Critical.AlarmGroups

/-! A uniformly bounded reading of the restricted noise tape is an
independent proxy away from its cell. An exceptional set, estimated in
the original law, is sufficient for the two-slot covariance. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)
  {w B K γ t : ℝ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

private theorem separate (hj : j < r.k) (x u : UnitTorus) (F G : Tape j → ℝ)
    (hf : Measurable F) (hg : Measurable G) {D : ℝ}
    (hx : ∀ a b : Tape j, (∀ l, ∀ z ∈ testing D x, (a l z).re = (b l z).re) → F a = F b)
    (hu : ∀ a b : Tape j, (∀ l, ∀ z ∈ testing D u, (a l z).re = (b l z).re) → G a = G b)
    (hd : 2*(D+m.padding φ i r j) < dist x u) :
    IndepFun (fun ω => F (m.data W φ i r j ω))
      (fun ω => G (m.data W φ i r j ω)) (supply P) := by
  let c : Bool → UnitTorus := fun b => cond b u x
  let X : Bool → Tape j → ℝ := fun b => cond b G F
  have he : Pairwise fun p q => 2*(D+m.padding φ i r j) < dist (c p) (c q) := by
    intro p q hpq
    cases p <;> cases q
    · exact (hpq rfl).elim
    · exact hd
    · rw [dist_comm]; exact hd
    · exact (hpq rfl).elim
  have hi : iIndepFun (fun p ω => X p (m.data W φ i r j ω)) (supply P) := by
    refine separated_groups W φ i m r j hj (fun p => testing D (c p))
      (fun p => Metric.closedBall (c p) (D+m.padding φ i r j))
      (fun _ => Metric.isClosed_closedBall.isCompact) ?_ ?_ X ?_ ?_
    · intro p y hy z hz
      exact Metric.mem_closedBall.mpr ((dist_triangle z y (c p)).trans
        ((add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hy)).trans_eq
          (add_comm _ _)))
    · intro p q hpq
      refine Set.disjoint_left.mpr fun y hy hz => ?_
      apply not_le_of_gt (he hpq)
      rw [two_mul]
      exact (dist_triangle (c p) y (c q)).trans
        (add_le_add ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hy))
          (Metric.mem_closedBall.mp hz))
    · intro p
      cases p
      · exact hf
      · exact hg
    · intro p
      cases p
      · exact hx
      · exact hu
  exact hi.indepFun (by decide : false ≠ true)

def RegionalSlots (V : Space Ω → UnitTorusOperator) (ht : 0 < t) (w B K γ : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ D : ℝ, 2*(D+m.padding φ i r j) < K*(R*w) ∧
  ∀ x y : UnitTorus, ∃ (F : Tape j → ℝ) (E : Set (Space Ω)), Measurable F ∧
    (∀ a, |F a| ≤ B) ∧ (R*w ≤ dist x y → F = 0) ∧
    (∀ a b : Tape j, (∀ l, ∀ u ∈ testing D x, (a l u).re = (b l u).re) → F a = F b) ∧
    (supply P) E ≤ ENNReal.ofReal ((Real.exp (-(γ*R)))^2) ∧
    (∀ᵐ z ∂supply P, z ∉ E →
      ‖slot ht w V x y z - (F (m.data W φ i r j z) : ℂ)‖ ≤ B*Real.exp (-(γ*R)))

variable {W φ i m r j}

theorem RegionalSlots.proxies (h : RegionalSlots W φ i m r j V ht w B K γ)
    (k : Kernel (supply P) V ht) (hj : j < r.k) (hB : 0 ≤ B) (hγ : 0 < γ)
    (ha : ∀ x y, ∀ᵐ z ∂supply P, ‖slot ht w V x y z‖ ≤ B) :
    Proxies (supply P) V ht w ((3+Real.exp γ)*B) K γ := by
  intro R hR
  by_cases h₁ : 1 ≤ R
  · obtain ⟨D,hD,hY⟩ := h R h₁
    choose Y E hm hb hf hh hd he using hY
    let T (x y : UnitTorus) (ω) := Y x y (m.data W φ i r j ω)
    have hT (x y) : Measurable (T x y) := (hm x y).comp (m.data_measurable W φ i r j)
    refine ⟨T,hT,fun x y => .of_forall fun z => (hb x y _).trans
      (le_mul_of_one_le_left hB (by linarith only [Real.exp_pos γ])),?_,?_,?_⟩
    · intro x y
      let F := slot ht w V x y - fun z => (T x y z : ℂ)
      have hm' : Measurable F := (slot_measurable k w x y).sub
        (Complex.continuous_ofReal.measurable.comp (hT x y))
      have hb' : ∀ᵐ z ∂supply P, ‖F z‖ ≤ 2*B := by
        filter_upwards [ha x y] with z hz
        rw [two_mul]
        apply (norm_sub_le _ _).trans
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add hz (hb x y _)
      refine (off_small hm' (by positivity) (by positivity) (Real.exp_pos _).le
        (hd x y) (he x y) hb').trans (ENNReal.ofReal_le_ofReal ?_)
      linarith only [mul_nonneg (mul_nonneg (Real.exp_pos γ).le hB) (Real.exp_pos (-(γ*R))).le]
    · intro x y hxy
      funext ω
      exact congrFun (hf x y hxy) _
    · intro x y u v hv
      exact separate W φ i m r j hj x u (Y x y) (Y u v) (hm x y) (hm u v)
        (hh x y) (hh u v) (hD.trans_le hv)
  · refine ⟨fun _ _ => 0,fun _ _ => measurable_const,fun _ _ => .of_forall fun _ => ?_,
      ?_,fun _ _ _ => rfl,?_⟩
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      positivity
    · intro x y
      simp only [Pi.zero_apply,Complex.ofReal_zero,show (fun _ : Space Ω => (0:ℂ)) = 0 from rfl,sub_zero]
      have h' : eLpNorm (slot ht w V x y) 2 (supply P) ≤ ENNReal.ofReal B := by
        simpa only [measure_univ,ENNReal.one_rpow,one_mul] using eLpNorm_le_of_ae_bound (p := 2) (ha x y)
      refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
      have he : 1 ≤ Real.exp γ*Real.exp (-(γ*R)) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]
        nlinarith only [hγ,lt_of_not_ge h₁]
      linarith only [mul_le_mul_of_nonneg_left he hB,mul_nonneg hB (Real.exp_pos (-(γ*R))).le]
    · intro x y u v _
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro A B _ _
      by_cases h₀ : (0:ℝ) ∈ A <;> by_cases h₁ : (0:ℝ) ∈ B <;>
        simp [Set.preimage,h₀,h₁]

end Critical.Shield.Alarm

