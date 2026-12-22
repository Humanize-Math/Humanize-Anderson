import Critical.JointRemainder

/-! Crude Lipschitz bound for the full triangular mask history.
Both histories use the original tape. The cutoff radius squared in
the decision estimate cancels the scale in the insertion, so each
step costs a fixed factor even on the exceptional samples. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B c v : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i))
  (d : Kinetic) (hn : 0 < n) {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hl : 0 ≤ L) (hb : 0 < B) (fit : Fits s N n m.width.B)
  (hg : d.D = (matrixKinetic G hG).D) (hp : Principal d) (good : s.Good N n)
  (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
  (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)

theorem smoothAt_contract (k : ℕ) : ‖smoothAt r hn k‖ ≤ 1 := by
  have ht := r.pos (k+1)
  exact (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
    (by positivity : 0 < Real.sqrt (r.t (k+1))/20) (χ_measurable _)
    (χ_range _) (χ_inner ht)).contract

include hl hb fit hg hp good norms hc hv

theorem decision_step {U : ℝ} (hu : 0 ≤ U) (hs : Switch U)
    (k : ℕ) (hk : k < r.k) (z : Space Ω) (x : UnitTorus) :
    let a := matrixHeat G hG
    let Q := fun w => (m.live W φ i r B w d a hn k).start
    |m.decisionAt W φ i r B d a hn v k z x - m.decisionAt W φ i r B d a hn c k z x| ≤
      m.gain U * r.t (k+1) * ‖(Q v).V z - (Q c).V z‖ := by
  intro a Q
  have he (w : ℝ) (hw : |w-1| ≤ L/i.ε^2) :
      Screen.Lower a (Screen.form ((Q w).A z)) (r.t (k+1)) (10*s.δ) := by
    have hh := m.same_start W φ i r B w d a hn k k le_rfl z
    change (m.startAt i r B w d a hn k k).A (m.data W φ i r k z) = (Q w).A z at hh
    rw [← hh]
    exact m.replay_gap i r B w d hn k hG fit hg hp good _
      (base_clipped i B w d k hl hb hw _) k hk
  have href (w : ℝ) : (Q w).ref = d :=
    (m.rule W r a n).principal r hn (original W φ i B w d) k
  rw [decisionAt,decisionAt,Rule.equation,Rule.equation]
  exact m.mask_variation r a hu hs n k (Q v) (Q c) ((href v).trans (href c).symm)
    z (m.input W r n k) (he v hv) (he c hc)
    (norms _ (Real.sqrt_pos.mpr (r.pos _)) (Real.sqrt_le_one.mpr (r.unit _ hk))) x

theorem initial_to_layer {U : ℝ} (hu : 0 ≤ U) (hs : Switch U)
    (k : ℕ) (hk : k ≤ r.k) (z : Space Ω) :
    let a := matrixHeat G hG
    let Q := fun w => (m.live W φ i r B w d a hn k).start
    ‖(Q v).V z - (Q c).V z‖ ≤ (1+s.M*m.gain U)^k * |v-c| := by
  induction k with
  | zero =>
    intro a Q
    change ‖(original W φ i B v d).V z - (original W φ i B c d).V z‖ ≤ _
    rw [original_shift,pow_zero,one_mul]
    refine (norm_smul_le ((v-c:ℝ):ℂ) (1:Operator)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  | succ k ih =>
    intro a Q
    let V := fun w => (m.live W φ i r B w d a hn k).start.V z
    let Δ := ‖V v - V c‖
    let D := fun w => m.decisionAt W φ i r B d a hn w k z
    let C := fun w => m.insert W φ i r B d a hn w k z
    have he (w : ℝ) : (Q w).V z = V w + C w := rfl
    have ht := r.pos (k+1)
    have hM := s.nonneg
    have hD : 0 ≤ Δ := norm_nonneg _
    have hu' := m.gain_nonneg hu
    have h₁ := multiplication_variation (D v) (D c)
      (by positivity : 0 ≤ m.gain U * r.t (k+1) * Δ)
      (m.decision_step W φ i r d hn hG hl hb fit hg hp good norms hc hv hu hs k hk z)
    have h₂ : ‖C v - C c‖ ≤ s.M*m.gain U*Δ := by
      dsimp only [C]
      rw [m.insert_eq,m.insert_eq]
      refine (correction_variation _ _ _ _ _).trans ((mul_le_mul ?_ h₁
        (norm_nonneg _) (by positivity : 0 ≤ s.M/r.t (k+1))).trans_eq ?_)
      · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
        have hf := smoothAt_contract i r hn k
        exact (mul_le_of_le_one_right (by positivity) hf).trans
          (mul_le_of_le_one_right (by positivity) hf)
      · field_simp
        ring
    rw [he,he,add_sub_add_comm,pow_succ',mul_assoc]
    exact ((norm_add_le _ _).trans (add_le_add (le_refl _) h₂)).trans
      ((show Δ+s.M*m.gain U*Δ = (1+s.M*m.gain U)*Δ by ring).le.trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by positivity)))

def crudeRate (U : ℝ) := m.gain U + (s.M*m.gain U)*s.loss.K

theorem decision_crude {U : ℝ} (hu : 0 ≤ U) (hs : Switch U)
    (hN : 1 ≤ N) (k : ℕ) (hk : k < r.k) (z : Space Ω) (x : UnitTorus) :
    let a := matrixHeat G hG
    |m.decisionAt W φ i r B d a hn v k z x - m.decisionAt W φ i r B d a hn c k z x| ≤
      r.t (k+1) * Real.exp (m.crudeRate U*N) * |v-c| := by
  have hu' := m.gain_nonneg hu
  have ht := r.pos (k+1)
  have hM := s.nonneg
  refine (m.decision_step W φ i r d hn hG hl hb fit hg hp good norms hc hv hu hs k hk z x).trans
    ((mul_le_mul_of_nonneg_left
      (m.initial_to_layer W φ i r d hn hG hl hb fit hg hp good norms hc hv hu hs k hk.le z)
      (by positivity : 0 ≤ m.gain U * r.t (k+1))).trans ?_)
  rw [← mul_assoc,mul_comm (m.gain U),mul_assoc (r.t (k+1))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ ht.le
  have h₁ : m.gain U ≤ Real.exp (m.gain U) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₂ : 1+s.M*m.gain U ≤ Real.exp (s.M*m.gain U) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ k) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,crudeRate]
  have hh : (k : ℝ) ≤ s.loss.K*N := (Nat.cast_le.mpr hk.le).trans r.count
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hM hu'), mul_le_mul_of_nonneg_left hN hu']

end Critical.Shield.Method
