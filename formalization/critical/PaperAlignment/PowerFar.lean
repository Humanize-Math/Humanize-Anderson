import PaperAlignment.PowerBoundary

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
section
variable {E : ℕ → UnitTorus → ℝ}
theorem surfaceEven_finset (he : ∀ i, Continuous (E i)) (s : Finset ℕ) :
    surfaceEven eP (fun x => ∑ i ∈ s, E i x) ≤ ∑ i ∈ s, surfaceEven eP (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [surfaceEven]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (surfaceEven_add eP (he _) (continuous_finset_sum _ (fun i _ => he i))).trans
      (add_le_add le_rfl ih)

theorem surfaceEven_range (he : ∀ i, Continuous (E i)) (hij : i ≤ j) (hk : j-i ≤ k)
    (hu : ∀ l ∈ Finset.Ico i (j+1), surfaceEven eP (E l)^(order eP) ≤ C) :
    surfaceEven eP (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x)^(order eP) ≤ ((k:ℝ)+1)^(order eP)*C := by
  have hn : (Finset.Ico i (j+1)).Nonempty :=
    ⟨i,Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hij⟩⟩
  obtain ⟨l,hl,hm⟩ := Finset.exists_max_image (Finset.Ico i (j+1)) (fun l => surfaceEven eP (E l)) hn
  have hc : ((Finset.Ico i (j+1)).card:ℝ) ≤ k+1 := by
    rw [Nat.card_Ico]
    exact_mod_cast (show j+1-i ≤ k+1 by omega)
  have he' := (surfaceEven_finset eP he (Finset.Ico i (j+1))).trans (Finset.sum_le_card_nsmul _ _ _ hm)
  rw [nsmul_eq_mul] at he'
  have hb := he'.trans (mul_le_mul_of_nonneg_right hc (surfaceEven_nonneg eP _))
  refine (pow_le_pow_left₀ (surfaceEven_nonneg eP _) hb (order eP)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hu _ hl) (by positivity)

theorem allowanceEven_mono {w d x y : ℝ} (h : x ≤ y) :
    allowanceEven eP w d x ≤ allowanceEven eP w d y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) ((order_even eP).pow_nonneg _))

theorem allowanceEven_nn {w d x : ℝ} (h : 0 ≤ x) : 0 ≤ allowanceEven eP w d x := by
  unfold allowanceEven
  have hw := (order_even eP).pow_nonneg d
  positivity


end

section

variable {U E : ℕ → UnitTorus → ℝ} {d H L A : ℝ}
theorem Growth.integratedEven {p q : UnitTorus → ℝ} {F : Field} {K : ℝ}
    (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : ∀ x, 0 ≤ U i x) (he : ∀ l x, 0 ≤ E l x) (hc : ∀ l, Continuous (E l))
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ A) (hy : ∀ x, ‖F x‖ ≤ p x * U j x + E j x)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hw : ∀ x, U i x ^ (order eP) ≤ C/s^4*weighted a x f (order eP))
    (hq : ∀ x, p x^(order eP) ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb : ∀ l ∈ Finset.Ico i (j+1), surfaceEven eP (E l)^(order eP) ≤ B) :
    massP (order eP) F ≤ 2^(order eP)*(L*A)^(order eP)*((k:ℝ)+1)^(order eP)*B + 2^(order eP)*L^(order eP)*C*K*massP (order eP) f := by
  have he' : Continuous (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x) :=
    continuous_finset_sum _ (fun i _ => hc i)
  have hn := mul_nonneg (zero_le_one.trans hl) (zero_le_one.trans hA)
  refine (Quartic.integratedEven eP (continuous_const.mul he') hC ha hs hm hw hq hz
    (fun x => h.total hd (hu x) (fun l => he l x) hi hij hj hk hL hl hA
      (hp x).1 (hp x).2 (hy x))).trans (add_le_add ?_ le_rfl)
  rw [surfaceEven_scale eP he' hn, mul_pow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (surfaceEven_range eP hc hij hk hb)
    (by positivity : 0 ≤ 2^(order eP)*(L*A)^(order eP))).trans_eq (by ring)


end

section
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {r b J K L T : ℝ}

theorem splitEven {F : Field} {p q : UnitTorus → ℝ}
    {U V E : UnitTorus → ℝ} (hE : Continuous E)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hu : ∀ x, U x ^ (order eP) ≤ C/s^4*weighted a x f (order eP))
    (hp : ∀ x, p x^(order eP) ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb : 0 ≤ b) (hr : 0 < r)
    (hv : ∀ x, V x ^ (order eP) ≤ C/r^4*weighted b x g (order eP))
    (hw : ∀ y, (∫ x, window b y x) ≤ T*r^4)
    (h₁ : ∀ x, ‖F x‖ ≤ L*p x*U x+E x ∨ ‖F x‖ ≤ J*V x+E x) :
    massP (order eP) F ≤ 2^(order eP)*surfaceEven eP E^(order eP) +
      (2^(order eP)*L^(order eP)*C*K*massP (order eP) f + 2^(order eP)*J^(order eP)*C*T*massP (order eP) g) := by
  let c := 2^(order eP)*L^(order eP)*(C/s^4)
  let d := 2^(order eP)*J^(order eP)*(C/r^4)
  have hl := (order_even eP).pow_nonneg L
  have hj := (order_even eP).pow_nonneg J
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hf := (weighted_fubiniEven eP hm ha f).1
  have hh (x : UnitTorus) : ‖F x‖^(order eP) ≤ 2^(order eP)*E x^(order eP) +
      (c*(q x * weighted a x f (order eP)) + d*weighted b x g (order eP)) := by
    have hq : 0 ≤ q x := (show 0 ≤ p x ^ (order eP) from (order_even eP).pow_nonneg _).trans (hp x)
    rcases h₁ x with h|h
    · have h' := (pow_le_pow_left₀ (norm_nonneg _) h (order eP)).trans (sumEven eP _ _)
      have hd' := mul_le_mul (hp x) (hu x) ((order_even eP).pow_nonneg _) hq
      have hh := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2^(order eP)*L^(order eP))
      unfold c
      rw [mul_pow,mul_pow] at h'
      linarith only [h',hh,mul_nonneg hd (weighted_nn b x g (order eP))]
    · have h' := (pow_le_pow_left₀ (norm_nonneg _) h (order eP)).trans (sumEven eP _ _)
      have hh := mul_le_mul_of_nonneg_left (hv x) (by positivity : 0 ≤ 2^(order eP)*J^(order eP))
      unfold d
      rw [mul_pow] at h'
      linarith only [h',hh,mul_nonneg hc (mul_nonneg hq (weighted_nn a x f (order eP)))]
  have hi : Integrable (fun x => 2^(order eP)*E x^(order eP)) ν := ci (by fun_prop)
  have hj : Integrable (fun x => weighted b x g (order eP)) ν := ci (weighted_ctsEven eP b g)
  have h := integral_mono (ci (by fun_prop)) (hi.add ((hf.const_mul c).add (hj.const_mul d))) hh
  change massP (order eP) F ≤ ∫ x, 2^(order eP)*E x^(order eP) + (c*(q x * weighted a x f (order eP)) + d*weighted b x g (order eP)) at h
  have hfg : Integrable (fun x => c*(q x * weighted a x f (order eP)) + d*weighted b x g (order eP)) ν :=
    (hf.const_mul c).add (hj.const_mul d)
  rw [integral_add hi hfg,integral_add (hf.const_mul c)
    (hj.const_mul d),integral_const_mul,integral_const_mul,integral_const_mul] at h
  rw [surfaceEven_pow eP hE]
  refine h.trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · refine (mul_le_mul_of_nonneg_left (weighted_leEven eP hm ha f hz) hc).trans_eq ?_
    unfold c
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_left (weighted_integral_boundEven eP hb g hw) hd).trans_eq ?_
    unfold d
    field_simp
    ring


end

section
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {U E : ℕ → UnitTorus → ℝ} {d H L A r b J T : ℝ}

theorem Growth.farEven {p q : UnitTorus → ℝ} {F : Field} {K : ℝ}
    (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : ∀ x, 0 ≤ U i x) (he : ∀ l x, 0 ≤ E l x) (hc : ∀ l, Continuous (E l))
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ A) (hy : ∀ x, ‖F x‖ ≤ p x * U j x + E j x)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hw : ∀ x, U i x ^ (order eP) ≤ C/s^4*weighted a x f (order eP))
    (hq : ∀ x, 0 ≤ q x ∧ (J < p x → p x^(order eP) ≤ q x))
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb' : 0 ≤ b) (hr : 0 < r)
    (hv : ∀ x, U j x ^ (order eP) ≤ C/r^4*weighted b x g (order eP))
    (ho : ∀ y, (∫ x, window b y x) ≤ T*r^4)
    (hy' : ∀ x, 0 ≤ U j x)
    (hb : ∀ l ∈ Finset.Ico i (j+1), surfaceEven eP (E l)^(order eP) ≤ B) :
    massP (order eP) F ≤ 2^(order eP)*(L*A)^(order eP)*((k:ℝ)+1)^(order eP)*B + (2^(order eP)*L^(order eP)*C*K*massP (order eP) f +
      2^(order eP)*J^(order eP)*C*T*massP (order eP) g) := by
  have he' : Continuous (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x) :=
    continuous_finset_sum _ (fun i _ => hc i)
  have hn := mul_nonneg (zero_le_one.trans hl) (zero_le_one.trans hA)
  let P (x) := if J < p x then p x else 0
  have hp' (x) : P x ^ (order eP) ≤ q x := by
    unfold P
    split_ifs with h
    · exact (hq x).2 h
    · simpa only [zero_pow ((order_pos eP).ne')] using (hq x).1
  refine (splitEven eP (L:=L) (J:=J) ((show Continuous (fun _ : UnitTorus => L*A) from continuous_const).mul he') hC ha hs hm hw hp' hz hb' hr hv ho
    (F:=F) ?_).trans (add_le_add ?_ le_rfl)
  · intro x
    by_cases h' : J < p x
    · left
      have hh := h.total hd (hu x) (fun l => he l x) hi hij hj hk hL hl hA
        (hp x).1 (hp x).2 (hy x)
      simpa only [P,if_pos h'] using hh
    · right
      refine (hy x).trans (add_le_add (mul_le_mul_of_nonneg_right (le_of_not_gt h') (hy' x)) ?_)
      have hv : E j x ≤ ∑ l ∈ Finset.Ico i (j+1), E l x :=
        Finset.single_le_sum (f:=fun l => E l x) (fun l _ => he l x)
          (Finset.mem_Ico.mpr ⟨hij,Nat.lt_succ_self _⟩)
      exact hv.trans (le_mul_of_one_le_left ((he j x).trans hv)
        (one_le_mul_of_one_le_of_one_le hl hA))
  rw [surfaceEven_scale eP he' hn, mul_pow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (surfaceEven_range eP hc hij hk hb)
    (by positivity : 0 ≤ 2^(order eP)*(L*A)^(order eP))).trans_eq (by ring)


end

end Critical.Shield.Spatial.Quartic
