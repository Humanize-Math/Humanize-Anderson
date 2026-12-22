import Critical.AnnulusPowerSplit

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {U E : ℕ → UnitTorus → ℝ} {d H L A r b J T : ℝ}

theorem Growth.far16 {p q : UnitTorus → ℝ} {F : Field} {K : ℝ}
    (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : ∀ x, 0 ≤ U i x) (he : ∀ l x, 0 ≤ E l x) (hc : ∀ l, Continuous (E l))
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ A) (hy : ∀ x, ‖F x‖ ≤ p x * U j x + E j x)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hw : ∀ x, U i x ^ 16 ≤ C/s^4*weighted a x f 16)
    (hq : ∀ x, 0 ≤ q x ∧ (J < p x → p x^16 ≤ q x))
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb' : 0 ≤ b) (hr : 0 < r)
    (hv : ∀ x, U j x ^ 16 ≤ C/r^4*weighted b x g 16)
    (ho : ∀ y, (∫ x, window b y x) ≤ T*r^4)
    (hy' : ∀ x, 0 ≤ U j x)
    (hb : ∀ l ∈ Finset.Ico i (j+1), sixteen (E l)^16 ≤ B) :
    mass16 F ≤ 65536*(L*A)^16*((k:ℝ)+1)^16*B + (65536*L^16*C*K*mass16 f +
      65536*J^16*C*T*mass16 g) := by
  have he' : Continuous (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x) :=
    continuous_finset_sum _ (fun i _ => hc i)
  have hn := mul_nonneg (zero_le_one.trans hl) (zero_le_one.trans hA)
  let P (x) := if J < p x then p x else 0
  have hp' (x) : P x ^ 16 ≤ q x := by
    unfold P
    split_ifs with h
    · exact (hq x).2 h
    · simpa only [zero_pow (by decide : (16:ℕ) ≠ 0)] using (hq x).1
  refine (split16 (L:=L) (J:=J) ((show Continuous (fun _ : UnitTorus => L*A) from continuous_const).mul he') hC ha hs hm hw hp' hz hb' hr hv ho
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
  rw [sixteen_scale he' hn, mul_pow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sixteen_range hc hij hk hb)
    (by positivity : 0 ≤ 65536*(L*A)^16)).trans_eq (by ring)

end Critical.Shield.Spatial.Quartic
